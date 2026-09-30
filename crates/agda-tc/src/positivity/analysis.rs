//! `Agda.TypeChecking.Positivity.OccurrenceAnalysis`: walking a definition's
//! internal syntax and emitting occurrence-graph edges.
//!
//! Upstream is a `ReaderT OccEnv TCM` traversal whose `local`s carry an
//! [`OccursPath`], an [`Occurrence`], a target [`Node`], a binder count and the
//! occurrence information of the enclosing definition's arguments.  Every case
//! is "descend into the children under a modified environment", which is why
//! the whole thing turns into a **worklist**: a [`Work`] item is a subterm
//! paired with its [`Ctx`], and handling one item pushes its children with
//! their own contexts.  Nothing needs a continuation, so nothing needs the Rust
//! stack.
//!
//! # Deviations from the Haskell original
//!
//! * **Explicit stack.** The traversal's depth follows the depth of a term
//!   *after* normalisation, which is unbounded; a recursive descent here would
//!   be a stack overflow on a deep enough constructor type.  Everything in this
//!   file iterates.
//! * **Paths are arena handles.**  Upstream shares [`OccursPath`] prefixes for
//!   free because Haskell is lazy and the path is a chain of thunks.  A
//!   `Box`-chained [`OccursPath`] cannot be shared between siblings, so
//!   pushing one into a worklist would clone the whole prefix at every step —
//!   quadratic.  [`PathArena`] stores `(parent, step)` pairs and hands out a
//!   four-byte [`PathId`], which restores the sharing; the full
//!   [`OccursPath`] is materialised only when an edge is actually recorded.
//! * **No `unSpine`.**  Upstream normalises `Def f [.., Proj p, ..]` into
//!   `Def p [Apply (Def f [..]), ..]` before matching, which needs to
//!   *allocate* terms.  This traversal is read-only over the arena, so a spine
//!   containing a projection is handled conservatively and recorded as
//!   [`Incompleteness::Unported`] — see [`Analyser::spine_has_projection`].
//! * **The traversal is read-only.**  It takes `&TCState` and never `&mut`.
//!   Everything that needs reduction (`normalise`, `telView`) happens in
//!   [`compute_def_occurrences`] *before* the traversal starts, which is also
//!   what keeps the borrow checker out of the worklist.
//!
//! # Soundness
//!
//! Everywhere this traversal cannot follow the syntax it does two things:
//! records a [`Incompleteness`] on the graph (so the verdict becomes
//! [`super::Positivity::CannotDecide`]) **and** emits a [`Occurrence::Mixed`]
//! edge (so that even a caller who ignored the flag cannot be told
//! "strictly positive").  [`Analyser::give_up`] is the single place that does
//! both; grep for it to find every gap.

use rustc_hash::FxHashMap;

use crate::monad::state::{Defn, TCState};
use crate::positivity::graph::{Incompleteness, OccGraph};
use crate::positivity::occurrence::{
    Edge, Node, Occurrence, OccursPath, OccursWhere, Step,
};
use crate::positivity::PositivityPolicy;
use crate::syntax_internal::{
    DomId, Elim, LevelId, Pattern, QNameId, Sort, SortId, Telescope, Term, TermId, Tier, Type,
};
use agda_syntax::position::Range;
use agda_utils::SemiRing;

/* -------------------------------------------------------------------------- */
/* Paths                                                                      */
/* -------------------------------------------------------------------------- */

/// A handle into a [`PathArena`].
///
/// `PathId::ROOT` is [`OccursPath::Root`].  Four bytes and `Copy`, so a
/// [`Ctx`] can be copied into a worklist entry without touching the heap.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PathId(u32);

impl PathId {
    /// [`OccursPath::Root`].
    pub const ROOT: PathId = PathId(u32::MAX);
}

/// The prefix-sharing store for [`OccursPath`]s.
///
/// Upstream gets this sharing from laziness.  Here it is explicit: a path is a
/// `(parent, step)` pair, so extending a path is one push and copying a path is
/// copying a `u32`.
#[derive(Clone, Debug, Default)]
pub struct PathArena {
    steps: Vec<(PathId, Step)>,
}

impl PathArena {
    /// Extend `parent` by one step.
    pub fn push(&mut self, parent: PathId, step: Step) -> PathId {
        let id = u32::try_from(self.steps.len()).expect("path arena exceeded 2^32 steps");
        self.steps.push((parent, step));
        PathId(id)
    }

    /// Materialise a path as the [`OccursPath`] the error message wants.
    ///
    /// `O(depth)`, and only ever called when an edge is actually recorded.
    #[must_use]
    pub fn build(&self, p: PathId) -> OccursPath {
        let mut rev: Vec<Step> = Vec::new();
        let mut cur = p;
        while cur != PathId::ROOT {
            let (parent, step) = self.steps[cur.0 as usize];
            rev.push(step);
            cur = parent;
        }
        rev.reverse();
        OccursPath::from_steps(&rev)
    }

    /// How deep a path is.  Used by the tests that check sharing.
    #[must_use]
    pub fn depth(&self, p: PathId) -> usize {
        let mut n = 0;
        let mut cur = p;
        while cur != PathId::ROOT {
            cur = self.steps[cur.0 as usize].0;
            n += 1;
        }
        n
    }
}


/* -------------------------------------------------------------------------- */
/* The environment                                                            */
/* -------------------------------------------------------------------------- */

/// `DefArgInEnv`: which argument of the enclosing definition a local variable
/// came from, and that argument's own polarity list.
#[derive(Clone, Debug)]
pub struct DefArgInEnv {
    /// The top-level argument index the variable was bound at.
    pub arg_index: u32,
    /// The occurrences of *that argument's* own arguments, from its type.
    pub polarities: Vec<Occurrence>,
}

/// `OccEnv`, minus the pieces that live on the [`Analyser`] itself.
///
/// 28 bytes and `Copy`.  That is the point: it goes into the worklist by value.
#[derive(Clone, Copy, Debug)]
struct Ctx {
    /// The definition currently being walked.
    top_def: QNameId,
    /// Index into [`Analyser::arg_envs`].
    args: u32,
    /// The node the edges point *at*.
    target: Node,
    /// The path from `target` to here.
    path: PathId,
    /// The occurrence of this position.
    occ: Occurrence,
    /// How many binders are between here and the definition's arguments.
    locals: u32,
}

impl Ctx {
    fn with_occ(self, occ: Occurrence) -> Ctx {
        Ctx { occ, ..self }
    }
}

/// The starting environment for one walk: the public half of [`Ctx`].
///
/// Exists because the three entry points below otherwise take seven
/// positional arguments of which four are `u32`-ish, which is the shape of
/// an argument-order bug.
#[derive(Clone, Debug)]
pub struct Start {
    /// The definition being walked.
    pub top_def: QNameId,
    /// The node that occurrences point at.
    pub target: Node,
    /// The occurrence information for the enclosing definition's arguments.
    pub arg_env: Vec<DefArgInEnv>,
    /// The path from `target` to the root of this walk.
    pub path: PathId,
    /// The occurrence of the root of this walk.
    pub occ: Occurrence,
    /// How many binders the root of this walk is under.
    pub locals: u32,
}

/* -------------------------------------------------------------------------- */
/* The worklist                                                               */
/* -------------------------------------------------------------------------- */

/// One item of the traversal's worklist.
#[derive(Clone, Debug)]
enum Work {
    Term(TermId, Ctx),
    Type(Type, Ctx),
    Sort(SortId, Ctx),
    Level(LevelId, Ctx),
    Dom(DomId, Ctx),
    Elim(Elim, Ctx),
    /// `unSpine (h es[..end])`, analysed without building it; see
    /// [`SpineHead`].
    Spined(SpineHead, std::rc::Rc<[Elim]>, usize, Ctx),
}

/// The head of a spine that `unSpine` has to take apart: `hasElims`'s three
/// cases.
///
/// # Deviation from the Haskell original
///
/// Upstream's `occurrences` begins with `unSpine`, which rewrites
/// `h [as, Proj p, bs]` into `Def p [Apply (h as), bs]`.  This traversal is
/// read-only over the arena and cannot build that term, so the rewrite is
/// represented instead: `Spined(h, es, end)` stands for `unSpine (h es[..end])`,
/// and an argument that would be the rebuilt inner application is an
/// [`SArg::Inner`] pointing at a shorter prefix of the same spine.  The
/// occurrences found are the ones upstream finds: each argument is attributed
/// to the definition `unSpine` would make it an argument of.
#[derive(Clone, Copy, Debug)]
enum SpineHead {
    Var(u32),
    Def(QNameId),
    MetaV,
}

/// One argument of a (possibly unspined) application.
#[derive(Clone, Debug)]
enum SArg {
    E(Elim),
    /// `Apply (h es[..end])`, the application `unSpine` moves under a
    /// projection.
    Inner(SpineHead, std::rc::Rc<[Elim]>, usize),
}

/* -------------------------------------------------------------------------- */
/* The analyser                                                               */
/* -------------------------------------------------------------------------- */

/// The occurrence-graph builder for one mutual block.
///
/// Read-only over the signature: construct it, feed it definitions with
/// [`Analyser::occurrences_in_term`] and friends, then take the
/// [`OccGraph`] with [`Analyser::finish`].
pub struct Analyser<'a> {
    st: &'a TCState,
    policy: PositivityPolicy,
    /// `Mutuals`: the names of the block, mapped to the *formal arity* beyond
    /// which every argument is `Mixed`.  `u32::MAX` for anything that is not a
    /// function, matching upstream's `maxBound`.
    mutuals: FxHashMap<QNameId, u32>,
    /// The name of the `∞` builtin, when the dialect has one.
    inf: Option<QNameId>,
    graph: OccGraph,
    paths: PathArena,
    arg_envs: Vec<Vec<DefArgInEnv>>,
    work: Vec<Work>,
}

impl<'a> Analyser<'a> {
    /// A fresh analyser over `st`, for the mutual block `mutuals`.
    #[must_use]
    pub fn new(
        st: &'a TCState,
        policy: PositivityPolicy,
        mutuals: FxHashMap<QNameId, u32>,
        inf: Option<QNameId>,
    ) -> Analyser<'a> {
        Analyser {
            st,
            policy,
            mutuals,
            inf: if policy.under_inf { inf } else { None },
            graph: OccGraph::new(),
            paths: PathArena::default(),
            // Slot 0 is the empty argument environment.
            arg_envs: vec![Vec::new()],
            work: Vec::new(),
        }
    }

    /// The graph built so far.
    #[must_use]
    pub fn finish(self) -> OccGraph {
        self.graph
    }

    /// The graph, for inspection mid-build.
    #[must_use]
    pub fn graph(&self) -> &OccGraph {
        &self.graph
    }

    /// Record a gap: a [`Incompleteness`] *and* a `Mixed` self-edge on the
    /// definition being walked.
    ///
    /// Both, deliberately.  The flag is what makes the verdict
    /// [`super::Positivity::CannotDecide`]; the edge is what makes the verdict
    /// non-positive even for a caller that never looks at the flag.  There is
    /// no way to reach this function and end up with "strictly positive".
    fn give_up(&mut self, why: Incompleteness, ctx: Ctx) {
        self.graph.note_incomplete(why);
        self.graph.add_raw_edge(
            Node::DefNode(ctx.top_def),
            Node::DefNode(ctx.top_def),
            Occurrence::Mixed,
        );
    }

    /* ---- environment helpers, i.e. upstream's `local`s ---- */

    fn under_path(&mut self, ctx: Ctx, step: Step) -> Ctx {
        Ctx {
            path: self.paths.push(ctx.path, step),
            ..ctx
        }
    }

    /// `underPathOcc f p`: extend the path and `otimes` the occurrence.
    fn under_path_occ(&mut self, ctx: Ctx, step: Step, p: Occurrence) -> Ctx {
        Ctx {
            path: self.paths.push(ctx.path, step),
            occ: ctx.occ.otimes(&p),
            ..ctx
        }
    }

    /// `underPathSetOcc f p`: extend the path and *replace* the occurrence.
    fn under_path_set_occ(&mut self, ctx: Ctx, step: Step, p: Occurrence) -> Ctx {
        Ctx {
            path: self.paths.push(ctx.path, step),
            occ: p,
            ..ctx
        }
    }

    fn arg_env(&self, ctx: Ctx) -> &[DefArgInEnv] {
        &self.arg_envs[ctx.args as usize]
    }

    /// Install a new `topDefArgs` and return the context that uses it.
    fn with_arg_env(&mut self, ctx: Ctx, env: Vec<DefArgInEnv>) -> Ctx {
        let ix = u32::try_from(self.arg_envs.len()).expect("too many argument environments");
        self.arg_envs.push(env);
        Ctx { args: ix, ..ctx }
    }

    /* ---- edges ---- */

    /// `addRawEdge`.
    fn add_raw_edge(&mut self, range: Range, occ: Occurrence, src: Node, tgt: Node, ctx: Ctx) {
        let witness = OccursWhere::new(range, self.paths.build(ctx.path));
        self.graph.add_edge(src, tgt, Edge::new(occ, witness));
    }

    /// `addEdge`: an edge from `src` to the current target, labelled with the
    /// current occurrence.  `Unused` edges are not recorded — `Unused` is
    /// `ozero`, so recording one would be the "`()` as edge label" mistake
    /// upstream warns about in `transitiveClosure`.
    fn add_edge(&mut self, range: Range, src: Node, ctx: Ctx) {
        if ctx.occ == Occurrence::Unused {
            return;
        }
        let target = ctx.target;
        self.add_raw_edge(range, ctx.occ, src, target, ctx);
    }

    /* ---- the traversal ---- */

    /// Turn a [`Start`] into the internal context.
    fn start(&mut self, s: Start) -> Ctx {
        let base = Ctx {
            top_def: s.top_def,
            args: 0,
            target: s.target,
            path: s.path,
            occ: s.occ,
            locals: s.locals,
        };
        self.with_arg_env(base, s.arg_env)
    }

    /// Walk a term, recording occurrences into the graph.
    pub fn occurrences_in_term(&mut self, s: Start, t: TermId) {
        let ctx = self.start(s);
        self.work.push(Work::Term(t, ctx));
        self.run();
    }

    /// Walk a type.  Same contract as [`Analyser::occurrences_in_term`].
    pub fn occurrences_in_type(&mut self, s: Start, t: Type) {
        let ctx = self.start(s);
        self.work.push(Work::Type(t, ctx));
        self.run();
    }

    /// Walk a telescope.
    pub fn occurrences_in_telescope(&mut self, s: Start, tel: &Telescope) {
        let mut ctx = self.start(s);
        // `ComputeOccurrences (Tele a)`: each entry is under one more binder
        // than the last.
        for entry in &tel.entries {
            self.work.push(Work::Dom(entry.dom, ctx));
            ctx.locals += 1;
        }
        self.run();
    }

    /// Drain the worklist.
    fn run(&mut self) {
        while let Some(w) = self.work.pop() {
            match w {
                Work::Term(t, ctx) => self.term(t, ctx),
                Work::Type(ty, ctx) => self.ty(ty, ctx),
                Work::Sort(s, ctx) => self.sort(s, ctx),
                Work::Level(l, ctx) => self.level(l, ctx),
                Work::Dom(d, ctx) => self.dom(d, ctx),
                Work::Elim(e, ctx) => self.elim(e, ctx),
                Work::Spined(h, es, end, ctx) => self.spined(h, &es, end, ctx),
            }
        }
    }

    fn ty(&mut self, t: Type, ctx: Ctx) {
        // `occurrences (El _ v) = occurrences v`.  Upstream does *not* descend
        // into the sort of an `El`; sorts are reached from `Term::Sort` only.
        self.work.push(Work::Term(t.term, ctx));
    }

    fn dom(&mut self, d: DomId, ctx: Ctx) {
        let dom = self.st.terms.dom(d);
        let ty = dom.as_type();
        self.work.push(Work::Type(ty, ctx));
    }

    fn elim(&mut self, e: Elim, ctx: Ctx) {
        match e {
            Elim::Apply(_, t) => self.work.push(Work::Term(t, ctx)),
            // `IApply x y a`: upstream marks this "conservative" and descends
            // into all three.
            Elim::IApply(x, y, a) => {
                self.work.push(Work::Term(x, ctx));
                self.work.push(Work::Term(y, ctx));
                self.work.push(Work::Term(a, ctx));
            }
            // Upstream is `__IMPOSSIBLE__` here because `unSpine` has already
            // removed projections.  This port has no `unSpine`; a `Proj` is
            // handled where the spine is read, so reaching one here means a
            // bare projection elimination that was not part of a spine.
            Elim::Proj(_, _) => {
                self.give_up(
                    Incompleteness::Unported("projection elimination (no unSpine)"),
                    ctx,
                );
            }
        }
    }

    /// Push one argument for analysis under `ctx`.
    fn push_arg(&mut self, a: &SArg, ctx: Ctx) {
        match a {
            SArg::E(e) => self.work.push(Work::Elim(*e, ctx)),
            SArg::Inner(h, es, end) => self.work.push(Work::Spined(*h, es.clone(), *end, ctx)),
        }
    }

    /// `occurrences (unSpine (h es[..end]))`:
    ///
    /// ```haskell
    /// loop h res (Proj o f : es') = loop (Def f) [Apply (h (reverse res))] es'
    /// ```
    ///
    /// The *last* projection in the prefix is the outermost head: everything
    /// before it becomes that projection's first argument, everything after it
    /// its remaining arguments.
    fn spined(&mut self, h: SpineHead, es: &std::rc::Rc<[Elim]>, end: usize, ctx: Ctx) {
        let last_proj = es[..end]
            .iter()
            .rposition(|e| matches!(e, Elim::Proj(..)));
        match last_proj {
            None => {
                let args: Vec<SArg> = es[..end].iter().map(|e| SArg::E(*e)).collect();
                match h {
                    SpineHead::Var(x) => self.var(x, &args, ctx),
                    SpineHead::Def(q) => self.def(q, &args, ctx),
                    SpineHead::MetaV => {
                        // `MetaV m es -> underPathSetOcc MetaArg Mixed (occurrences es)`.
                        let c = self.under_path_set_occ(ctx, Step::MetaArg, Occurrence::Mixed);
                        for a in &args {
                            self.push_arg(a, c);
                        }
                    }
                }
            }
            Some(k) => {
                let Elim::Proj(_, p) = es[k] else {
                    unreachable!("rposition found a projection")
                };
                let mut args: Vec<SArg> = Vec::with_capacity(end - k);
                args.push(SArg::Inner(h, es.clone(), k));
                args.extend(es[k + 1..end].iter().map(|e| SArg::E(*e)));
                self.def(p, &args, ctx);
            }
        }
    }

    fn term(&mut self, t: TermId, ctx: Ctx) {
        let term = self.st.terms.term(t);
        let tier = Tier::of(t.raw());
        match term {
            Term::Var(x, es) => {
                let es: std::rc::Rc<[Elim]> = self.st.terms.elims(tier, es).into();
                let n = es.len();
                self.spined(SpineHead::Var(x), &es, n, ctx);
            }
            Term::Def(q, es) => {
                let es: std::rc::Rc<[Elim]> = self.st.terms.elims(tier, es).into();
                let n = es.len();
                self.spined(SpineHead::Def(q), &es, n, ctx);
            }
            Term::Con(_, _, es) => {
                // `Con _ _ es -> occurrences es`: the constructor head
                // contributes nothing; only the arguments do.
                let es: Vec<Elim> = self.st.terms.elims(tier, es).to_vec();
                // A constructor's spine holds only applications (`Term::Con`'s
                // invariant), and upstream's `hasElims` has no `Con` case, so
                // a projection here is a malformed term: a gap, not a guess.
                if es.iter().any(|e| matches!(e, Elim::Proj(..))) {
                    self.give_up(Incompleteness::Unported("projection in a Con spine"), ctx);
                    return;
                }
                for e in es {
                    self.work.push(Work::Elim(e, ctx));
                }
            }
            Term::MetaV(_, es) => {
                let es: std::rc::Rc<[Elim]> = self.st.terms.elims(tier, es).into();
                let n = es.len();
                self.spined(SpineHead::MetaV, &es, n, ctx);
            }
            Term::Pi(d, b) => {
                // `Pi a b -> underPathOcc LeftOfArrow JustNeg (occurrences a)
                //            >> occurrences b`.
                //
                // This is the heart of the whole check: everything to the left
                // of an arrow flips sign.
                let dom_ctx = self.under_path_occ(ctx, Step::LeftOfArrow, Occurrence::JustNeg);
                self.work.push(Work::Dom(d, dom_ctx));
                let mut body_ctx = ctx;
                if matches!(b.kind, crate::syntax_internal::AbsKind::Abs) {
                    body_ctx.locals += 1;
                }
                self.work.push(Work::Type(b.body, body_ctx));
            }
            Term::Lam(_, b) => {
                let mut inner = ctx;
                if matches!(b.kind, crate::syntax_internal::AbsKind::Abs) {
                    inner.locals += 1;
                }
                self.work.push(Work::Term(b.body, inner));
            }
            Term::Level(l) => self.work.push(Work::Level(l, ctx)),
            Term::Lit(_) => {}
            Term::Sort(s) => {
                // Issue #8688: an occurrence inside a sort counts, and how much
                // it counts depends on `--cumulativity`.
                let o = self.policy.sort_occurrence;
                let ctx = self.under_path_occ(ctx, Step::InSort, o);
                self.work.push(Work::Sort(s, ctx));
            }
            // Issue #4371: this information is also used for the occurs check,
            // so we look under `DontCare`.
            Term::DontCare(t) => self.work.push(Work::Term(t, ctx)),
            Term::Dummy(_, _) => {}
        }
    }

    /// `Var x es`.
    fn var(&mut self, x: u32, es: &[SArg], ctx: Ctx) {
        if x < ctx.locals {
            // A locally bound variable: we record no occurrence for the
            // variable itself, and every argument is `Mixed` — we know nothing
            // about how a local function uses its arguments.
            let inner = ctx.with_occ(ctx.occ.otimes(&Occurrence::Mixed));
            for (i, e) in es.iter().enumerate() {
                let i = u32::try_from(i).unwrap_or(u32::MAX);
                let c = self.under_path(inner, Step::VarArg(i, Occurrence::Mixed));
                self.push_arg(e, c);
            }
            return;
        }

        // Bound in one of the enclosing definition's arguments.
        let ix = (x - ctx.locals) as usize;
        let env = self.arg_env(ctx);
        let Some(info) = env.get(ix) else {
            // Upstream indexes with `!!` and would crash.  A crash is not an
            // answer; an unknown variable means the argument environment does
            // not describe this term, so nothing about it is trustworthy.
            self.give_up(
                Incompleteness::MissingDefinition("variable outside the argument environment"),
                ctx,
            );
            return;
        };
        let arg_index = info.arg_index;
        let polarities = info.polarities.clone();

        self.add_edge(Range::default(), Node::ArgNode(ctx.top_def, arg_index), ctx);

        for (i, e) in es.iter().enumerate() {
            let iu = u32::try_from(i).unwrap_or(u32::MAX);
            // Past the end of the polarity list every argument is `Mixed`.
            let p = polarities.get(i).copied().unwrap_or(Occurrence::Mixed);
            // `occurrencesInDefArgArg`.
            if p == Occurrence::Unused {
                continue;
            }
            let c = self.under_path_occ(ctx, Step::VarArg(iu, p), p);
            self.push_arg(e, c);
        }
    }

    /// `Def d es`.
    fn def(&mut self, d: QNameId, es: &[SArg], ctx: Ctx) {
        // `∞`: its principal argument is guarded.
        if self.inf == Some(d) {
            match es.len() {
                0 | 1 => {}
                2 => {
                    let c = self.under_path_occ(ctx, Step::UnderInf, Occurrence::GuardPos);
                    self.push_arg(&es[1], c);
                }
                _ => self.give_up(Incompleteness::UnsupportedTerm("over-applied ∞"), ctx),
            }
            return;
        }

        if let Some(&arity) = self.mutuals.get(&d) {
            self.def_mutual(d, arity, es, ctx);
        } else {
            self.def_external(d, es, ctx);
        }
    }

    /// A definition in the same mutual block.
    fn def_mutual(&mut self, d: QNameId, arity: u32, es: &[SArg], ctx: Ctx) {
        let range = Range::default();
        self.add_edge(range.clone(), Node::DefNode(d), ctx);
        if es.is_empty() {
            // Upstream skips `mutualDefOcc` in this case.
            return;
        }
        let Some(def_occ) = self.mutual_def_occ(d) else {
            self.give_up(Incompleteness::MissingDefinition("mutual definition"), ctx);
            return;
        };
        for (i, e) in es.iter().enumerate() {
            let iu = u32::try_from(i).unwrap_or(u32::MAX);
            if iu >= arity {
                // Beyond the formal arity every argument occurs `Mixed` in the
                // definition — the analysis cannot see an arity that depends on
                // an argument's value.
                self.add_raw_edge(
                    range.clone(),
                    Occurrence::Mixed,
                    Node::ArgNode(d, iu),
                    Node::DefNode(d),
                    ctx,
                );
            }
            // `occurrencesInMutDefArg`: the target moves to the *argument*
            // node of the mutual definition, and the occurrence is reset.
            if def_occ == Occurrence::Unused {
                continue;
            }
            let mut c = self.under_path_set_occ(ctx, Step::MutDefArg(d, iu), def_occ);
            c.target = Node::ArgNode(d, iu);
            self.push_arg(e, c);
        }
    }

    /// A definition from outside the block: its `defArgOccurrences` are
    /// already known.
    fn def_external(&mut self, d: QNameId, es: &[SArg], ctx: Ctx) {
        let Some(def) = self.st.def_id(d).and_then(|i| self.st.definition(i)) else {
            self.give_up(Incompleteness::MissingDefinition("applied definition"), ctx);
            return;
        };

        if matches!(def.the_def, Defn::Constructor(_)) {
            // A constructor's arguments are strictly positive in it.
            for (i, e) in es.iter().enumerate() {
                let iu = u32::try_from(i).unwrap_or(u32::MAX);
                let c = self.under_path_occ(ctx, Step::DefArg(d, iu), Occurrence::StrictPos);
                self.push_arg(e, c);
            }
            return;
        }

        let arg_occs = def.arg_occurrences.clone();
        let Some(def_occ) = self.mutual_def_occ(d) else {
            self.give_up(Incompleteness::MissingDefinition("applied definition"), ctx);
            return;
        };
        let outer = ctx.with_occ(ctx.occ.otimes(&def_occ));

        for (i, e) in es.iter().enumerate() {
            let iu = u32::try_from(i).unwrap_or(u32::MAX);
            // Upstream falls back to `getOccurrencesFromType` past the end of
            // `defArgOccurrences`, which needs `--polarity` and a reduction.
            // Without it, every such argument is `Mixed` — which is exactly
            // what `getOccurrencesFromType` returns with `--polarity` off, and
            // is the conservative direction in any case.
            let p = arg_occs.get(i).copied().unwrap_or(Occurrence::Mixed);
            if p == Occurrence::Unused {
                continue;
            }
            let c = self.under_path_occ(outer, Step::DefArg(d, iu), p);
            self.push_arg(e, c);
        }
    }

    /// `mutualDefOcc`: the occurrence to start a definition's body with.
    ///
    /// `GuardPos` for a datatype and for a no-eta record — a constructor
    /// *guards* its arguments — and `StrictPos` for everything else.
    fn mutual_def_occ(&self, q: QNameId) -> Option<Occurrence> {
        let def = self.st.def_id(q).and_then(|i| self.st.definition(i))?;
        Some(match &def.the_def {
            Defn::Datatype(_) => Occurrence::GuardPos,
            Defn::Record(r) if !eta_is_on(r) => Occurrence::GuardPos,
            _ => Occurrence::StrictPos,
        })
    }

    fn level(&mut self, l: LevelId, ctx: Ctx) {
        // `occurrences (Max _ as) = occurrences as`,
        // `occurrences (Plus _ l) = occurrences l`.
        let plus: Vec<_> = self.st.terms.level_plus(l).to_vec();
        for p in plus {
            self.work.push(Work::Term(p.atom, ctx));
        }
    }

    fn sort(&mut self, s: SortId, ctx: Ctx) {
        let tier = Tier::of(s.raw());
        match self.st.terms.sort(s) {
            Sort::Univ(_, l) => self.work.push(Work::Level(l, ctx)),
            Sort::Inf(_, _)
            | Sort::SizeUniv
            | Sort::LockUniv
            | Sort::LevelUniv
            | Sort::IntervalUniv => {}
            // NB: the `Dom` of a `PiSort` is deliberately *not* descended
            // into — it is the type of the domain, one level below, and is
            // only stored for context extension.
            Sort::PiSort(_, s1, s2) => {
                let c = self.under_path(ctx, Step::LeftOfArrow);
                self.work.push(Work::Sort(s1, c));
                let mut inner = ctx;
                if matches!(s2.kind, crate::syntax_internal::AbsKind::Abs) {
                    inner.locals += 1;
                }
                self.work.push(Work::Sort(s2.body, inner));
            }
            Sort::FunSort(s1, s2) => {
                let c = self.under_path(ctx, Step::LeftOfArrow);
                self.work.push(Work::Sort(s1, c));
                self.work.push(Work::Sort(s2, ctx));
            }
            Sort::UnivSort(s) => self.work.push(Work::Sort(s, ctx)),
            // `MetaS x es` and `DefS q es` are the applications `x es` and
            // `q es` that happen to be sorts, so upstream reuses the `Term`
            // cases rather than duplicating their (subtle) treatment.
            Sort::MetaS(_, es) => {
                let es: Vec<Elim> = self.st.terms.elims(tier, es).to_vec();
                let c = self.under_path_set_occ(ctx, Step::MetaArg, Occurrence::Mixed);
                for e in es {
                    self.work.push(Work::Elim(e, c));
                }
            }
            Sort::DefS(q, es) => {
                let es: std::rc::Rc<[Elim]> = self.st.terms.elims(tier, es).into();
                let n = es.len();
                self.spined(SpineHead::Def(q), &es, n, ctx);
            }
            Sort::DummyS(_) => {}
        }
    }

    /* ---- clauses ---- */

    /// `addClauseArgMatches`: every argument a clause matches on occurs in the
    /// definition.
    ///
    /// **This is the Mikan fork.**  The occurrence is
    /// [`PositivityPolicy::matched_args`]: `Mixed` for Agda, `StrictPos` for
    /// Mikan (`21fcc92e44`).  Everything else about the function is identical
    /// between the dialects.
    /// # `absurd`: the deviation this port has to compensate for here
    ///
    /// Upstream's `checkLHS` **splits** on an absurd pattern, so the clause
    /// arrives with a properly-matching pattern in that position and
    /// `properlyMatching` says `True`.  This port does not split: `rules::lhs`
    /// "binds a telescope slot named `()` and records the emptiness
    /// obligation" (see `rules::def`'s header), so `f ()` arrives as a plain
    /// `VarP` — and `properly_matching(VarP) == false`.
    ///
    /// That is a **wrong accept**, and a measured one.  With
    ///
    /// ```agda
    /// abort : (A : Set) {_ : ⊥} → A
    /// abort A {}
    /// test : (x y : ⊥) → abort Bool {x} ≡ abort Bool {y}
    /// test x y = refl
    /// ```
    ///
    /// (`~/agda/test/Fail/Issue2580`), the `⊥` argument was `Unused`, hence
    /// `Nonvariant`, hence **skipped by `conversion::compare_elims`**, so the
    /// two sides compared equal and `refl` checked.  `agda` 2.9.0 rejects it
    /// `[UnequalTerms]`, and `-v tc.polarity.set:20` shows why: it gets
    /// `Polarity of abort from positivity: [_, *]` — the second argument is
    /// `Invariant` precisely because the absurd clause matched on it.
    ///
    /// The name the slot gets is not usable as the test: `use_names_from_pattern`
    /// only writes `()` for a **visible** absurd pattern, and Issue2580's is
    /// hidden.  What is always true of an absurd clause is that it has **no
    /// body**, so that is the test.
    ///
    /// It is an over-approximation: upstream would mark only the absurd
    /// position, this marks every top-level argument of that clause.  The
    /// error is in the direction of *more* `Invariant`, hence more arguments
    /// compared, hence more rejection — the direction this build is allowed to
    /// be wrong in.  It goes away when `rules::lhs` splits on absurd patterns.
    fn add_clause_arg_matches(
        &mut self,
        pats: &[Pattern<crate::syntax_internal::DBPatVar>],
        absurd: bool,
        ctx: Ctx,
    ) {
        let occ = self.policy.matched_args;
        let ctx = self.under_path_set_occ(ctx, Step::Matched, occ);
        for (i, p) in pats.iter().enumerate() {
            if absurd || properly_matching(p) {
                let iu = u32::try_from(i).unwrap_or(u32::MAX);
                self.add_edge(Range::default(), Node::ArgNode(ctx.top_def, iu), ctx);
            }
        }
    }

    /// `ComputeOccurrences Clause`.
    ///
    /// `pats`/`body` are taken apart by the caller because a [`Clause`] holds
    /// its patterns behind a `Box<[NamedArg<_>]>` and this keeps the borrow
    /// short.
    ///
    /// [`Clause`]: crate::syntax_internal::Clause
    pub fn occurrences_in_clause(
        &mut self,
        top_def: QNameId,
        target: Node,
        path: PathId,
        occ: Occurrence,
        pats: &[Pattern<crate::syntax_internal::DBPatVar>],
        body: Option<TermId>,
    ) {
        let base = Ctx {
            top_def,
            args: 0,
            target,
            path,
            occ,
            locals: 0,
        };

        // TODO #3733 upstream: `hasDefP ps` clauses (hcomp/transp) are skipped
        // there.  Skipping is not sound in this port's sense — a skipped clause
        // is an unexamined occurrence — so it is a recorded gap instead.
        if pats.iter().any(has_def_p) {
            self.give_up(
                Incompleteness::Unported("hcomp/transp clause (upstream TODO #3733)"),
                base,
            );
            return;
        }

        self.add_clause_arg_matches(pats, body.is_none(), base);

        // `collectArgs`: map each pattern variable's de Bruijn index to the
        // top-level argument it was bound in.
        let mut by_index: Vec<(u32, u32)> = Vec::new();
        for (i, p) in pats.iter().enumerate() {
            let iu = u32::try_from(i).unwrap_or(u32::MAX);
            collect_pattern_vars(p, iu, &mut by_index);
        }
        // Upstream builds an `IntMap` and takes `elems`, i.e. ascending by de
        // Bruijn index; the argument environment is then indexed by
        // `x - locals`.
        by_index.sort_by_key(|&(v, _)| v);
        by_index.dedup_by_key(|&mut (v, _)| v);
        let env: Vec<DefArgInEnv> = by_index
            .into_iter()
            .map(|(_, arg_index)| DefArgInEnv {
                arg_index,
                polarities: Vec::new(),
            })
            .collect();

        let Some(body) = body else {
            // An absurd clause has no body and nothing can occur in it.
            return;
        };
        let ctx = self.with_arg_env(base, env);
        self.work.push(Work::Term(body, ctx));
        self.run();
    }

    /// The path arena, for callers that need to build a starting path.
    pub fn paths_mut(&mut self) -> &mut PathArena {
        &mut self.paths
    }

    /// Record a gap from outside the traversal — used by the driver for the
    /// parts of `computeDefOccurrences` that are not ported.
    pub fn note_gap(&mut self, why: Incompleteness, top_def: QNameId) {
        self.graph.note_incomplete(why);
        self.graph.add_raw_edge(
            Node::DefNode(top_def),
            Node::DefNode(top_def),
            Occurrence::Mixed,
        );
    }

    /// Add an edge without a traversal context, for the driver's index and
    /// size-index edges.
    pub fn add_plain_edge(&mut self, src: Node, tgt: Node, occ: Occurrence, path: PathId) {
        if occ == Occurrence::Unused {
            return;
        }
        let witness = OccursWhere::new(Range::default(), self.paths.build(path));
        self.graph.add_edge(src, tgt, Edge::new(occ, witness));
    }
}

/// Is eta enabled for this record?
///
/// `mutualDefOcc` gives a no-eta record `GuardPos`, like a datatype: without
/// eta the constructor really does guard its fields.
fn eta_is_on(r: &crate::monad::state::RecordData) -> bool {
    use crate::monad::state::EtaEquality;
    matches!(
        r.eta_equality,
        EtaEquality::Specified(true) | EtaEquality::Inferred(true)
    )
}

/// `properlyMatching`: does this pattern actually match, as opposed to merely
/// binding?
///
/// Upstream lives in `TypeChecking.Patterns.Match` and consults the signature
/// to see whether a `ConP` is an eta record (which does not properly match
/// unless a subpattern does).  This version does not, and answers `true` for
/// every `ConP` — which over-counts matches.
///
/// Over-counting is the safe direction *for Agda*, where a matched argument is
/// `Mixed`: more `Mixed` edges means more rejection.  It is **not** the safe
/// direction under Mikan's policy, where a matched argument is `StrictPos` and
/// over-counting would manufacture strict positivity out of nothing.  The
/// driver therefore records a gap when the policy is Mikan's; see
/// `check_strictly_positive`.
fn properly_matching<X>(p: &Pattern<X>) -> bool {
    match p {
        Pattern::VarP(_, _) | Pattern::DotP(_, _) => false,
        Pattern::LitP(_, _) | Pattern::ProjP(_, _) | Pattern::DefP(_, _, _) => true,
        Pattern::ConP(_, _, _) => true,
        Pattern::IApplyP(_, _, _, _) => false,
    }
}

/// `hasDefP`: does the pattern contain a `DefP`, i.e. is this an
/// hcomp/transp-generated clause?
fn has_def_p<X>(p: &Pattern<X>) -> bool {
    match p {
        Pattern::DefP(_, _, _) => true,
        Pattern::ConP(_, _, ps) => ps.iter().any(|a| has_def_p(&a.thing.thing)),
        _ => false,
    }
}

/// Collect `(de Bruijn index, top-level argument index)` for every variable
/// bound by a pattern.
///
/// Iterative: a pattern's depth is user-controlled.
fn collect_pattern_vars(
    p: &Pattern<crate::syntax_internal::DBPatVar>,
    arg_index: u32,
    out: &mut Vec<(u32, u32)>,
) {
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::VarP(_, v) => out.push((v.index, arg_index)),
            Pattern::IApplyP(_, _, _, v) => out.push((v.index, arg_index)),
            Pattern::ConP(_, _, ps) | Pattern::DefP(_, _, ps) => {
                for a in ps.iter() {
                    stack.push(&a.thing.thing);
                }
            }
            Pattern::DotP(_, _) | Pattern::LitP(_, _) | Pattern::ProjP(_, _) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::positivity::occurrence::Step;

    #[test]
    fn a_path_arena_shares_prefixes() {
        let mut a = PathArena::default();
        let root = PathId::ROOT;
        let p1 = a.push(root, Step::LeftOfArrow);
        let p2 = a.push(p1, Step::InIndex);
        let p3 = a.push(p1, Step::InSort);
        // Two siblings, one shared prefix: three cells, not four.
        assert_eq!(a.steps.len(), 3);
        assert_eq!(a.depth(p2), 2);
        assert_eq!(a.depth(p3), 2);
    }

    #[test]
    fn a_path_arena_rebuilds_the_occurs_path_root_first() {
        let mut a = PathArena::default();
        let p = a.push(PathId::ROOT, Step::LeftOfArrow);
        let p = a.push(p, Step::InIndex);
        let path = a.build(p);
        assert_eq!(path.steps(), vec![Step::LeftOfArrow, Step::InIndex]);
    }

    #[test]
    fn the_root_path_is_root() {
        let a = PathArena::default();
        assert_eq!(a.build(PathId::ROOT), OccursPath::Root);
        assert_eq!(a.depth(PathId::ROOT), 0);
    }

    /// `extend` must be the inverse of `steps`, for every constructor — the
    /// same exhaustiveness `occurrence.rs` checks from the other direction.
    #[test]
    fn every_step_extends_to_the_matching_constructor() {
        let q = crate::syntax_internal::QNameId(7);
        let all = [
            Step::LeftOfArrow,
            Step::DefArg(q, 1),
            Step::MutDefArg(q, 2),
            Step::UnderInf,
            Step::VarArg(3, Occurrence::JustNeg),
            Step::MetaArg,
            Step::ConArgType(q),
            Step::IndArgType(q),
            Step::ConEndpoint(q),
            Step::InClause(4),
            Step::Matched,
            Step::InIndex,
            Step::InSort,
            Step::InDefOf(q),
        ];
        for s in all {
            assert_eq!(OccursPath::from_steps(&[s]).steps(), vec![s]);
        }
    }

    /// The arena must not use the Rust stack when rebuilding, and must not be
    /// quadratic when extending.  200 000 nested steps is far past a recursive
    /// `build`.
    #[test]
    fn a_deep_path_rebuilds_without_the_rust_stack() {
        let mut a = PathArena::default();
        let mut p = PathId::ROOT;
        for _ in 0..200_000 {
            p = a.push(p, Step::LeftOfArrow);
        }
        assert_eq!(a.depth(p), 200_000);
        let path = a.build(p);
        assert_eq!(path.steps().len(), 200_000);
    }

    #[test]
    fn pattern_variables_are_collected_with_their_argument_index() {
        use crate::syntax_internal::DBPatVar;
        use agda_utils::intern;
        let v = |i: u32| {
            Pattern::VarP(
                crate::syntax_internal::PatternInfoId(0),
                DBPatVar {
                    name: intern("x"),
                    index: i,
                },
            )
        };
        let mut out = Vec::new();
        collect_pattern_vars(&v(3), 0, &mut out);
        collect_pattern_vars(&v(1), 1, &mut out);
        out.sort();
        assert_eq!(out, vec![(1, 1), (3, 0)]);
    }

    #[test]
    fn a_variable_pattern_does_not_properly_match() {
        use crate::syntax_internal::DBPatVar;
        use agda_utils::intern;
        let p: Pattern<DBPatVar> = Pattern::VarP(
            crate::syntax_internal::PatternInfoId(0),
            DBPatVar {
                name: intern("x"),
                index: 0,
            },
        );
        assert!(!properly_matching(&p));
    }
}
