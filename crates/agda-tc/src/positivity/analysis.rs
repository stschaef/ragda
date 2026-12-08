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
//! * **`unSpine` without allocation.**  Upstream rewrites `h [.., Proj p, ..]`
//!   into `Def p [Apply (h [..]), ..]` before matching, which allocates the
//!   inner application.  Here the inner application is described instead —
//!   head plus a *prefix* of the original contiguous spine, an
//!   [`ElimRef::Spine`] — and unspined again when walked.  See
//!   [`Analyser::spine`].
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
    DomId, Elim, Elims, LevelId, Pattern, QNameId, Sort, SortId, Telescope, Term, TermId, Tier, Type,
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

/// The head of a neutral spine that `unSpine` can rewrite: upstream's
/// `SpineHead` (`Syntax/Internal.hs:1316`), minus the payload of `SHMetaV`,
/// which the analysis never reads.
#[derive(Clone, Copy, Debug)]
enum SpineHead {
    Var(u32),
    Def(QNameId),
    Meta,
}

/// An elimination as the traversal sees it *after* `unSpine`.
///
/// `unSpine` (`Syntax/Internal.hs:1316-1329`) turns `h es₁ (Proj p) es₂` into
/// `Def p (Apply (h es₁) : es₂)`, i.e. it *allocates* the inner application
/// `h es₁`.  This traversal is read-only over the arena, but it does not need
/// to allocate: `es₁` is a prefix of the original spine, and a prefix of a
/// contiguous [`Elims`] range is itself an [`Elims`] range.  So the inner
/// argument is described by the head and that prefix, [`ElimRef::Spine`], and
/// walking it is walking `h es₁` — which is `unSpine`d again in turn, so a
/// spine with several projections nests exactly as `unSpineLoop` builds it.
#[derive(Clone, Copy, Debug)]
enum ElimRef {
    /// An elimination of the original spine.
    Real(Elim),
    /// `Apply (defaultArg (h es))`: the application `h es`, unspined.
    Spine(SpineHead, Tier, Elims),
}

/// One item of the traversal's worklist.
#[derive(Clone, Copy, Debug)]
enum Work {
    Term(TermId, Ctx),
    Type(Type, Ctx),
    Sort(SortId, Ctx),
    Level(LevelId, Ctx),
    Dom(DomId, Ctx),
    Elim(ElimRef, Ctx),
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
    /// The name of the `∞` builtin, when there is one.
    inf: Option<QNameId>,
    graph: OccGraph,
    paths: PathArena,
    arg_envs: Vec<Vec<DefArgInEnv>>,
    work: Vec<Work>,
    /// Per definition of the block, the reducibility environment its body is
    /// analysed in; see [`Analyser::visible`].
    reds: FxHashMap<QNameId, crate::monad::base::RedEnv>,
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
            reds: FxHashMap::default(),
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
        let base = self.work.len();
        for entry in &tel.entries {
            self.work.push(Work::Dom(entry.dom, ctx));
            ctx.locals += 1;
        }
        self.work[base..].reverse();
        self.run();
    }

    /// Drain the worklist.
    ///
    /// In upstream's order, left to right (`occurrences a >> occurrences b`):
    /// each step pushes its parts first to last, and they are popped first
    /// to last.  The order decides which witness an edge keeps when two
    /// occurrences tie (`mergeEdges`), and the ordinals of
    /// [`OccursWhere::ordinal`].
    fn run(&mut self) {
        while let Some(w) = self.work.pop() {
            let base = self.work.len();
            match w {
                Work::Term(t, ctx) => self.term(t, ctx),
                Work::Type(ty, ctx) => self.ty(ty, ctx),
                Work::Sort(s, ctx) => self.sort(s, ctx),
                Work::Level(l, ctx) => self.level(l, ctx),
                Work::Dom(d, ctx) => self.dom(d, ctx),
                Work::Elim(e, ctx) => self.elim(e, ctx),
            }
            self.work[base..].reverse();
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

    fn elim(&mut self, e: ElimRef, ctx: Ctx) {
        let e = match e {
            ElimRef::Real(e) => e,
            // `Apply (defaultArg v)` where `v = h es` is the inner application
            // `unSpineLoop` built: `occurrences (Arg _ v) = occurrences v`.
            ElimRef::Spine(h, tier, es) => {
                self.spine(h, tier, es, ctx);
                return;
            }
        };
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
            // removed projections from every `Var`/`Def`/`MetaV` spine, and
            // [`Analyser::spine`] does the same.  The only remaining way here
            // is a `Proj` in a `Con` spine, which `unSpine` leaves alone and
            // the internal syntax does not allow; a crash is not an answer.
            Elim::Proj(_, _) => {
                self.give_up(
                    Incompleteness::Unported("projection elimination (no unSpine)"),
                    ctx,
                );
            }
        }
    }

    /// `occurrences (unSpine (h es))` for a `Var`, `Def` or `MetaV` head
    /// (`OccurrenceAnalysis.hs:449`, `unSpine` at `Syntax/Internal.hs:1316`).
    ///
    /// `unSpineLoop` walks the spine left to right and, at each `Proj p`,
    /// makes everything so far the single argument of `Def p`.  So the
    /// *outermost* head is the *last* projection: `h es₁ (Proj p) es₂` with no
    /// projection in `es₂` is `Def p (Apply (h es₁) : es₂)`, and `h es₁` is
    /// unspined in turn when the walk reaches it — as [`ElimRef::Spine`], one
    /// level per projection, with no recursion on the Rust stack.
    fn spine(&mut self, h: SpineHead, tier: Tier, es: Elims, ctx: Ctx) {
        let spine = self.st.terms.elims(tier, es);
        let last_proj = spine
            .iter()
            .rposition(|e| matches!(e, Elim::Proj(_, _)));
        match last_proj {
            Some(k) => {
                let Elim::Proj(_, p) = spine[k] else {
                    unreachable!("rposition found a projection")
                };
                // `es₁ = take k es`: a prefix of a contiguous range.
                let k16 = u16::try_from(k).expect("prefix of a u16-length spine");
                let inner = Elims { start: es.start, len: k16 };
                let mut args: Vec<ElimRef> = Vec::with_capacity(spine.len() - k);
                args.push(ElimRef::Spine(h, tier, inner));
                args.extend(spine[k + 1..].iter().map(|e| ElimRef::Real(*e)));
                self.def(p, &args, ctx);
            }
            None => {
                let args: Vec<ElimRef> = spine.iter().map(|e| ElimRef::Real(*e)).collect();
                match h {
                    SpineHead::Var(x) => self.var(x, &args, ctx),
                    SpineHead::Def(q) => self.def(q, &args, ctx),
                    SpineHead::Meta => {
                        // `MetaV m es -> underPathSetOcc MetaArg Mixed (occurrences es)`.
                        let ctx = self.under_path_set_occ(ctx, Step::MetaArg, Occurrence::Mixed);
                        for e in args {
                            self.work.push(Work::Elim(e, ctx));
                        }
                    }
                }
            }
        }
    }

    fn term(&mut self, t: TermId, ctx: Ctx) {
        let term = self.st.terms.term(t);
        let tier = Tier::of(t.raw());
        match term {
            Term::Var(x, es) => self.spine(SpineHead::Var(x), tier, es, ctx),
            Term::Def(q, es) => self.spine(SpineHead::Def(q), tier, es, ctx),
            Term::MetaV(_, es) => self.spine(SpineHead::Meta, tier, es, ctx),
            Term::Con(_, _, es) => {
                // `Con _ _ es -> occurrences es`: the constructor head
                // contributes nothing; only the arguments do.  `unSpine` does
                // not touch a `Con` spine (`hasProj` is only consulted for
                // `Var`/`Def`/`MetaV`); a `Proj` in one reaches
                // [`Analyser::elim`], which gives up.
                let es: Vec<Elim> = self.st.terms.elims(tier, es).to_vec();
                for e in es {
                    self.work.push(Work::Elim(ElimRef::Real(e), ctx));
                }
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
    fn var(&mut self, x: u32, es: &[ElimRef], ctx: Ctx) {
        if x < ctx.locals {
            // A locally bound variable: we record no occurrence for the
            // variable itself, and every argument is `Mixed` — we know nothing
            // about how a local function uses its arguments.
            let inner = ctx.with_occ(ctx.occ.otimes(&Occurrence::Mixed));
            for (i, e) in es.iter().enumerate() {
                let i = u32::try_from(i).unwrap_or(u32::MAX);
                let c = self.under_path(inner, Step::VarArg(i, Occurrence::Mixed));
                self.work.push(Work::Elim(*e, c));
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
            self.work.push(Work::Elim(*e, c));
        }
    }

    /// `Def d es`.
    fn def(&mut self, d: QNameId, es: &[ElimRef], ctx: Ctx) {
        // `∞`: its principal argument is guarded.
        if self.inf == Some(d) {
            match es.len() {
                0 | 1 => {}
                2 => {
                    let c = self.under_path_occ(ctx, Step::UnderInf, Occurrence::GuardPos);
                    self.work.push(Work::Elim(es[1], c));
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
    ///
    /// See [`occurrence_region`] for how its occurrences are counted.
    fn def_mutual(&mut self, d: QNameId, arity: u32, es: &[ElimRef], ctx: Ctx) {
        let range = Range::default();
        // `addEdge (getRange d) (DefNode d)`: the range is the one thing of
        // the witness this port cannot give; which occurrence of `d` this is
        // stands in for it (`OccursWhere::ordinal`).  Counted whether or not
        // the edge is recorded, as every written occurrence is.
        let path = self.paths.build(ctx.path);
        let steps = path.steps();
        let ordinal = match steps.first() {
            Some(&Step::InDefOf(f)) => self.graph.count_occurrence(d, (f, occurrence_region(f, steps.get(1)))),
            _ => 0,
        };
        if ctx.occ != Occurrence::Unused {
            let mut witness = OccursWhere::new(range.clone(), path);
            witness.ordinal = ordinal;
            self.graph.add_edge(Node::DefNode(d), ctx.target, Edge::new(ctx.occ, witness));
        }
        if es.is_empty() {
            // Upstream skips `mutualDefOcc` in this case.
            return;
        }
        let Some(def_occ) = self.mutual_def_occ(d, ctx.top_def) else {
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
            self.work.push(Work::Elim(*e, c));
        }
    }

    /// A definition from outside the block: its `defArgOccurrences` are
    /// already known.
    fn def_external(&mut self, d: QNameId, es: &[ElimRef], ctx: Ctx) {
        let Some(def) = self.st.def_id(d).and_then(|i| self.st.definition(i)) else {
            self.give_up(Incompleteness::MissingDefinition("applied definition"), ctx);
            return;
        };
        // `def <- lift $ getConstInfo d`, in the reducibility environment of
        // the definition whose body this is (`computeDefOccurrences q =
        // inConcreteOrAbstractMode q …`).  A definition hidden there comes back
        // as `alwaysMakeAbstract d`: `defArgOccurrences = []` — every argument
        // `Mixed` — and an `AbstractDefn`, whose `mutualDefOcc` is `StrictPos`.
        // Reading the raw entry instead would let an `abstract` type's
        // implementation vouch for the positivity of a type outside its block.
        if !self.visible(ctx.top_def, def) {
            if matches!(def.the_def, Defn::Constructor(_)) {
                // `getConstInfo`'s `SigAbstract`: an error upstream.
                self.give_up(Incompleteness::MissingDefinition("hidden abstract constructor"), ctx);
                return;
            }
            let outer = ctx.with_occ(ctx.occ.otimes(&Occurrence::StrictPos));
            for (i, e) in es.iter().enumerate() {
                let iu = u32::try_from(i).unwrap_or(u32::MAX);
                let c = self.under_path_occ(outer, Step::DefArg(d, iu), Occurrence::Mixed);
                self.work.push(Work::Elim(*e, c));
            }
            return;
        }

        if matches!(def.the_def, Defn::Constructor(_)) {
            // A constructor's arguments are strictly positive in it.
            for (i, e) in es.iter().enumerate() {
                let iu = u32::try_from(i).unwrap_or(u32::MAX);
                let c = self.under_path_occ(ctx, Step::DefArg(d, iu), Occurrence::StrictPos);
                self.work.push(Work::Elim(*e, c));
            }
            return;
        }

        let arg_occs = def.arg_occurrences.clone();
        let Some(def_occ) = self.mutual_def_occ(d, ctx.top_def) else {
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
            self.work.push(Work::Elim(*e, c));
        }
    }

    /// `mutualDefOcc`: the occurrence to start a definition's body with.
    ///
    /// `GuardPos` for a datatype and for a no-eta record — a constructor
    /// *guards* its arguments — and `StrictPos` for everything else.
    fn mutual_def_occ(&self, q: QNameId, top: QNameId) -> Option<Occurrence> {
        let def = self.st.def_id(q).and_then(|i| self.st.definition(i))?;
        // `mutualDefOcc <$> getConstInfo d`, seen from `top`'s reducibility
        // environment: a hidden definition is an `AbstractDefn`, which is
        // neither a `Datatype` nor a `Record`.
        if !self.visible(top, def) {
            return Some(Occurrence::StrictPos);
        }
        Some(match &def.the_def {
            Defn::Datatype(_) => Occurrence::GuardPos,
            Defn::Record(r) if !eta_is_on(r) => Occurrence::GuardPos,
            _ => Occurrence::StrictPos,
        })
    }

    /// Is `def` accessible from the body of `top` — `isAccessibleDef` in
    /// `inConcreteOrAbstractMode top`'s environment?
    ///
    /// A `top` with no recorded environment (see [`Analyser::set_red_envs`])
    /// is read in the initial `ConcreteMode`, in which every `abstract`
    /// definition is hidden: the direction that adds `Mixed` edges, never
    /// removes them.
    /// `isJust <$> isEtaRecordConstructor c` (`TypeChecking/Records.hs:506`),
    /// with the record looked up as `getConstInfo` would from `top`'s
    /// reducibility environment: a record hidden by `abstract` is not one.
    fn is_eta_record_constructor(&self, top: QNameId, c: crate::syntax_internal::ConHeadId) -> bool {
        let name = self.st.terms.con_head(c).name;
        let Some(Defn::Constructor(cd)) =
            self.st.def_id(name).and_then(|i| self.st.definition(i)).map(|d| &d.the_def)
        else {
            return false;
        };
        let Some(rdef) = self.st.def_id(cd.data_name).and_then(|i| self.st.definition(i)) else {
            return false;
        };
        if !self.visible(top, rdef) {
            return false;
        }
        matches!(&rdef.the_def, Defn::Record(r) if eta_is_on(r))
    }

    fn visible(&self, top: QNameId, def: &crate::monad::state::Definition) -> bool {
        let red = self.reds.get(&top).copied().unwrap_or_default();
        crate::opacity::is_accessible_def_in(red, self.st, def)
    }

    /// Record, for each definition of the block, the reducibility environment
    /// its body is analysed in.
    pub fn set_red_envs(&mut self, reds: FxHashMap<QNameId, crate::monad::base::RedEnv>) {
        self.reds = reds;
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
            // Both go through `unSpine` as the `Term` cases do.
            Sort::MetaS(_, es) => self.spine(SpineHead::Meta, tier, es, ctx),
            Sort::DefS(q, es) => self.spine(SpineHead::Def(q), tier, es, ctx),
            Sort::DummyS(_) => {}
        }
    }

    /* ---- clauses ---- */

    /// `addClauseArgMatches`: every argument a clause matches on occurs in the
    /// definition, with occurrence `Mixed`: matching on an argument says
    /// nothing about how it occurs, so the conservative answer is "both
    /// signs".
    ///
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
    ///
    /// # When the absurd position *is* known
    ///
    /// A clause whose absurd variables carry `PatOAbsurd` (the ones
    /// `rules::lhs` marks, and the absurd clauses coverage infers, which put
    /// `absurdP i` in as `Coverage.hs:174-177` does) is analysed exactly as
    /// upstream: `properlyMatching' True True` counts a `PatOAbsurd` variable
    /// as a match (`Patterns/Match.hs:429`) and nothing else extra.  The
    /// every-argument fallback is kept for a body-less clause with no such
    /// variable.  The difference is not cosmetic: an inferred absurd clause
    /// made every argument of a `with` function `Mixed` (1lab
    /// `Data.List.Membership`'s `lookup→member.go`), so an unused module
    /// parameter that upstream skips as `Nonvariant` was compared, and a proof
    /// agda accepts was rejected.
    fn add_clause_arg_matches(
        &mut self,
        pats: &[Pattern<crate::syntax_internal::DBPatVar>],
        absurd: bool,
        ctx: Ctx,
    ) {
        let occ = Occurrence::Mixed;
        let ctx = self.under_path_set_occ(ctx, Step::Matched, occ);
        let top = ctx.top_def;
        let terms = &self.st.terms;
        let is_absurd = |i: crate::syntax_internal::PatternInfoId| {
            terms.pattern_info(i).origin == crate::syntax_internal::PatOrigin::PatOAbsurd
        };
        let all = absurd && !pats.iter().any(|p| has_absurd_var(p, &is_absurd));
        let matches: Vec<bool> = pats
            .iter()
            .map(|p| all || properly_matching(p, &is_absurd, |c| self.is_eta_record_constructor(top, c)))
            .collect();
        for (i, m) in matches.into_iter().enumerate() {
            if m {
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

        // `instance ComputeOccurrences Clause` (Positivity/OccurrenceAnalysis.hs:580):
        //
        // ```haskell
        // -- TODO #3733: handle hcomp/transp clauses properly
        // if hasDefP ps then
        //   pure ()
        // ```
        //
        // A clause with a `DefP` pattern is never written by the user: it is
        // one of the `hcomp`/`transp` clauses the coverage checker adds to a
        // function that matches on a higher inductive type or (under
        // `--cubical-compatible`) an indexed family (`Coverage/Cubical.hs`;
        // `DefP` is built only there).  Its body is assembled from calls to
        // the function itself on the clause's sub-patterns plus the
        // composition operators at the function's codomain: what it adds is
        // occurrences of the function itself (whose value the user-written
        // clauses already give) and of names in the codomain's annotations.
        // The user-written clauses are analysed as before, so an occurrence a
        // user wrote is never lost here.  The skip has been upstream since
        // 46691c423e ("hide transp clauses from positivity checker") and is in
        // the `agda` 2.9.0 binary; `scripts/positivity-hit-oracle.sh` pins the
        // user-written clauses of such a function still being analysed.
        if pats.iter().any(has_def_p) {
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
/// Over-counting is the safe direction, because a matched argument is
/// `Mixed`: more `Mixed` edges means more rejection.
///
/// # The eta-record case (no longer over-counted)
///
/// ```haskell
/// ConP con ci ps    -- eta record constructors do not count as proper matches themselves
///   | conPRecord ci -> (isNothing <$> isEtaRecordConstructor (conName con)) `or2M` anyM (properlyMatching . namedArg) ps
///   | otherwise     -> return True
/// ```
///
/// (`TypeChecking/Patterns/Match.hs:430`.)  `is_eta_con` answers
/// `isEtaRecordConstructor`; the walk into the sub-patterns is iterative.
/// Counting the record pattern `(f , fs)` as a match made `[Record]`'s
/// argument `Mixed` where agda has it `++` (`Succeed/Issue1544`).
fn properly_matching<X>(
    p: &Pattern<X>,
    is_absurd: impl Fn(crate::syntax_internal::PatternInfoId) -> bool,
    is_eta_con: impl Fn(crate::syntax_internal::ConHeadId) -> bool,
) -> bool {
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            // `p | absP && patternOrigin p == Just PatOAbsurd -> return True`.
            Pattern::VarP(i, _) if is_absurd(*i) => return true,
            Pattern::VarP(_, _) | Pattern::DotP(_, _) | Pattern::IApplyP(_, _, _, _) => {}
            Pattern::LitP(_, _) | Pattern::ProjP(_, _) | Pattern::DefP(_, _, _) => return true,
            Pattern::ConP(c, ci, ps) => {
                if ci.record && is_eta_con(*c) {
                    stack.extend(ps.iter().map(|a| &a.thing.thing));
                } else {
                    return true;
                }
            }
        }
    }
    false
}

/// Does the pattern bind a variable whose origin is `PatOAbsurd`, at any
/// depth?
fn has_absurd_var<X>(p: &Pattern<X>, is_absurd: &impl Fn(crate::syntax_internal::PatternInfoId) -> bool) -> bool {
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::VarP(i, _) if is_absurd(*i) => return true,
            Pattern::ConP(_, _, ps) | Pattern::DefP(_, _, ps) => {
                stack.extend(ps.iter().map(|a| &a.thing.thing));
            }
            _ => {}
        }
    }
    false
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

/// The part of the source an occurrence under `InDefOf f` was written in, as
/// the step that names it: a constructor's declaration (`ConArgType`,
/// `IndArgType`, `ConEndpoint`) or a clause (`InClause`); anything else is
/// the definition's own body (a record's fields), named by `InDefOf f`.
/// [`OccursWhere::ordinal`] counts within one of these.
pub fn occurrence_region(f: QNameId, next: Option<&Step>) -> Step {
    match next {
        Some(s @ (Step::ConArgType(_) | Step::IndArgType(_) | Step::ConEndpoint(_) | Step::InClause(_))) => *s,
        _ => Step::InDefOf(f),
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
        assert!(!properly_matching(&p, |_| false, |_| false));
    }
}
