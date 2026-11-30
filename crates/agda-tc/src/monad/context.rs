//! `Agda.TypeChecking.Monad.Context`: the context, and Agda's *other*
//! checkpoints.
//!
//! # Two things called "checkpoint"
//!
//! The design uses the word for two unrelated objects, the second only in
//! passing as "an opaque handle".  They are named apart here:
//!
//! * [`crate::monad::state::UndoMark`] is the undo-journal token.  It is
//!   the backtracking mechanism.  Nothing to do with contexts.
//! * [`CheckpointId`] is Agda's `CheckpointId`: a name for a *context*,
//!   together with the substitution that carries terms from it into the
//!   current context.  Nothing to do with backtracking.
//!
//! This file is about the second.
//!
//! # The quadratic in upstream, and what we do instead
//!
//! Upstream keeps `envCheckpoints :: Map CheckpointId Substitution` **in the
//! environment**, mapping each live checkpoint to the substitution from it to
//! the *current* context.  Creating a checkpoint therefore has to re-point
//! every existing entry (`Monad/Context.hs:146`):
//!
//! ```haskell
//! x <- localTC (  set eCurrentCheckpoint chkpt
//!               . over eCheckpoints (Map.insert chkpt IdS . fmap (applySubst sub))
//!               ...) k
//! ```
//!
//! — an `applySubst` per live checkpoint, per new checkpoint.  And
//! `addContext (tel :: Telescope)` is `n` nested `underAbstraction'`
//! (`Monad/Context.hs:534-540`), so entering an `n`-entry telescope creates
//! `n` checkpoints and costs `O(n * |eCheckpoints|)` substitution
//! applications.
//!
//! [`add_context_tele`] fixes the first half: it builds the whole context
//! extension and a single `raiseS n`, so a telescope is one checkpoint.
//!
//! We also fix the second half: **each checkpoint stores
//! its substitution relative to its parent**, so creating one is O(1) and the
//! `fmap (applySubst sub)` disappears entirely.  Getting the substitution from
//! an older checkpoint to the current context becomes a walk up the tree
//! composing deltas — O(depth), paid only on the reads that actually need it
//! (`Generalize`, `Monad/Open`, and the module-parameter substitution), which
//! are rare compared with context extension.
//!
//! That divergence has a second payoff the design document would like: the map
//! leaves [`crate::monad::base::TCEnv`] altogether.  The checkpoint tree is
//! append-only, so it lives in `TCState` among the monotone fields, and the
//! environment carries a single 4-byte [`CheckpointId`].  An environment that
//! no longer owns a `Map` is an environment that can be `Clone`d by memcpy,
//! which is what the environment needs.

use crate::monad::base::{Tc, TCM};
use crate::monad::state::TCState;
use crate::substitute::{compose_subst, id_s, raise_s};
use crate::syntax_internal::{DomId, SubstId, Tele, TeleEntry, Telescope, Terms, Tier};
use agda_utils::Symbol;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* The context                                                                */
/* -------------------------------------------------------------------------- */

/// One context entry: `Dom (Name, Type)` upstream.
///
/// The type lives in the [`DomId`], so an entry is eight bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CxEntry {
    pub name: Symbol,
    pub dom: DomId,
}

/// A cell of the persistent context stack.
#[derive(Debug)]
struct CxNode {
    entry: CxEntry,
    parent: Option<Rc<CxNode>>,
    /// Cached, so [`Context::len`] is O(1) rather than a walk.
    len: u32,
}

/// `envContext`.
///
/// # Deviation from the Haskell original
///
/// A retention hazard upstream: `envContext` is a cons list of
/// `Dom (Name, Type)` **captured by every closure**, so every live meta and
/// every live constraint pins a whole context spine.
///
/// Here it is an `Rc`-linked persistent stack — O(1) push, O(1) clone, sharing
/// the whole tail — *and* it is interned to a [`ContextId`] whenever it is
/// stored anywhere long-lived, so a [`crate::monad::base::Closure`] holds four
/// bytes and pins nothing.
#[derive(Clone, Debug, Default)]
pub struct Context {
    head: Option<Rc<CxNode>>,
}

impl Context {
    /// The empty context.
    #[must_use]
    pub fn empty() -> Context {
        Context { head: None }
    }

    /// How many variables are in scope.  O(1).
    #[must_use]
    pub fn len(&self) -> u32 {
        self.head.as_ref().map_or(0, |n| n.len)
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// Push one variable.  O(1), and the tail is shared.
    pub fn push(&mut self, entry: CxEntry) {
        let len = self.len() + 1;
        self.head = Some(Rc::new(CxNode {
            entry,
            parent: self.head.take(),
            len,
        }));
    }

    /// Look a de Bruijn index up: index 0 is the innermost binder.
    #[must_use]
    pub fn lookup(&self, i: u32) -> Option<CxEntry> {
        let mut cur = self.head.as_ref()?;
        let mut k = i;
        loop {
            if k == 0 {
                return Some(cur.entry);
            }
            cur = cur.parent.as_ref()?;
            k -= 1;
        }
    }

    /// The entries, innermost first — the order upstream's `getContext`
    /// returns.
    #[must_use]
    pub fn entries_inner_first(&self) -> Vec<CxEntry> {
        let mut out = Vec::with_capacity(self.len() as usize);
        let mut cur = self.head.clone();
        while let Some(n) = cur {
            out.push(n.entry);
            cur = n.parent.clone();
        }
        out
    }

    /// The context as a [`Telescope`], outermost first — upstream's
    /// `getContextTelescope`.
    #[must_use]
    pub fn to_telescope(&self) -> Telescope {
        let mut es = self.entries_inner_first();
        es.reverse();
        Tele {
            entries: es
                .into_iter()
                .map(|e| TeleEntry {
                    name: e.name,
                    dom: e.dom,
                })
                .collect(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Interned contexts, for closures                                            */
/* -------------------------------------------------------------------------- */

/// A context, interned.  `0` is the empty context.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ContextId(pub u32);

impl ContextId {
    /// The empty context.
    pub const EMPTY: ContextId = ContextId(0);
}

/// The interned-context table.
///
/// Append-only and *not* journaled: the intern tables are monotone.
/// A rolled-back checkpoint leaves an unreferenced context interned, which is
/// the same trade the term arena makes.
///
/// Contexts are interned as a hash-consed list — each entry plus its parent's
/// id — so a context and every prefix of it are shared, and pushing one
/// variable onto an already-interned context is one hash lookup rather than a
/// copy of the whole spine.
#[derive(Debug)]
pub struct ContextTable {
    /// `(entry, parent)`, indexed by [`ContextId`].  Slot 0 is the empty
    /// context and its entry is never read.
    cells: Vec<(CxEntry, ContextId)>,
    ids: FxHashMap<(u32, u32, u32), ContextId>,
}

impl Default for ContextTable {
    fn default() -> Self {
        ContextTable::new()
    }
}

impl ContextTable {
    /// Bytes of this table's flat storage, for the memory census.
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        self.cells.capacity() * std::mem::size_of::<(CxEntry, ContextId)>()
            + self.ids.capacity() * (std::mem::size_of::<((u32, u32, u32), ContextId)>() + 1)
    }

    #[must_use]
    pub fn new() -> ContextTable {
        ContextTable {
            cells: vec![(
                CxEntry {
                    name: Symbol::from_index(0),
                    dom: DomId(0),
                },
                ContextId::EMPTY,
            )],
            ids: FxHashMap::default(),
        }
    }

    /// Extend an interned context by one entry.  O(1).
    pub fn extend(&mut self, parent: ContextId, e: CxEntry) -> ContextId {
        let key = (e.name.index(), e.dom.0, parent.0);
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let id = ContextId(self.cells.len() as u32);
        self.cells.push((e, parent));
        self.ids.insert(key, id);
        id
    }

    /// Intern a whole [`Context`].  O(n) the first time, O(n) hash lookups
    /// afterwards — but every prefix is shared, so the common case of
    /// interning a context that differs from an already-interned one by a few
    /// binders costs only those binders.
    pub fn intern(&mut self, cx: &Context) -> ContextId {
        let mut es = cx.entries_inner_first();
        es.reverse();
        let mut id = ContextId::EMPTY;
        for e in es {
            id = self.extend(id, e);
        }
        id
    }

    /// The entries of an interned context, innermost first.
    #[must_use]
    pub fn entries(&self, mut id: ContextId) -> Vec<CxEntry> {
        let mut out = Vec::new();
        while id != ContextId::EMPTY {
            let (e, parent) = self.cells[id.0 as usize];
            out.push(e);
            id = parent;
        }
        out
    }

    /// How many entries an interned context has.
    #[must_use]
    pub fn len(&self, id: ContextId) -> u32 {
        self.entries(id).len() as u32
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.cells.len() <= 1
    }

    /// How many distinct contexts are interned.  A statistics counter.
    #[must_use]
    pub fn count(&self) -> usize {
        self.cells.len()
    }

    /// Stop hash-consing onto the contexts interned since the table held `n`
    /// cells: `TCState::restore_module_checkpoint`, for a module whose
    /// contexts nothing holds any more and whose domains are about to be
    /// released.  The cells stay (12 bytes each), so a [`ContextId`] is never
    /// handed out twice; a stale one reaches a released domain, whose read
    /// panics.
    pub fn forget_since(&mut self, n: usize) {
        for i in n.max(1)..self.cells.len() {
            let (e, parent) = self.cells[i];
            let key = (e.name.index(), e.dom.0, parent.0);
            if self.ids.get(&key) == Some(&ContextId(i as u32)) {
                self.ids.remove(&key);
            }
        }
    }

    /// The first cell whose domain is a scratch handle at or above the
    /// promotion floor (`arena-paranoia`'s truncation check).
    #[must_use]
    pub fn first_young(&self, terms: &crate::syntax_internal::Terms) -> Option<usize> {
        (1..self.cells.len()).find(|&i| terms.young_dom(self.cells[i].0.dom))
    }

    /// Promote the domains of every cell interned since `from`, in place, so
    /// that the [`ContextId`]s closures hold stay valid across a scratch
    /// reclamation.  The intern key moves with the domain.
    pub fn promote_since(&mut self, terms: &mut crate::syntax_internal::Terms, from: u32) {
        for i in (from as usize).max(1)..self.cells.len() {
            let (e, parent) = self.cells[i];
            if !terms.young_dom(e.dom) {
                continue;
            }
            let dom = terms.promote_dom_pub(e.dom);
            self.ids.remove(&(e.name.index(), e.dom.0, parent.0));
            self.ids
                .entry((e.name.index(), dom.0, parent.0))
                .or_insert(ContextId(i as u32));
            self.cells[i].0.dom = dom;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Checkpoints                                                                */
/* -------------------------------------------------------------------------- */

/// Agda's `CheckpointId`: a name for a context.
///
/// [`CheckpointId::ROOT`] is the context a module starts in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct CheckpointId(pub u32);

impl CheckpointId {
    /// The outermost checkpoint, whose substitution to itself is `IdS`.
    pub const ROOT: CheckpointId = CheckpointId(0);
}

/// The checkpoint tree.
///
/// # Deviation from the Haskell original
///
/// See the module documentation.  Upstream stores, for every live checkpoint,
/// the substitution from it to the *current* context, and so must re-substitute
/// all of them whenever the context grows.  We store each checkpoint's
/// substitution **relative to its parent**:
///
/// ```text
///   Γ_c ⊢ delta[c] : Γ_{parent[c]}
/// ```
///
/// Creating a checkpoint is then a push, and
/// [`Checkpoints::substitution_from`] recovers upstream's
/// `checkpointSubstitution` by composing along the path — which is sound
/// because `composeS` is associative and
/// `applySubst (composeS ρ σ) = applySubst ρ . applySubst σ`.
///
/// The tree is append-only, so it lives among `TCState`'s monotone fields; the
/// journal only needs to pop the entries a rollback invalidates, which
/// `Undo::CheckpointAdded` does.
#[derive(Debug)]
pub struct Checkpoints {
    parent: Vec<CheckpointId>,
    delta: Vec<SubstId>,
}

impl Default for Checkpoints {
    fn default() -> Self {
        Checkpoints::new()
    }
}

impl Checkpoints {
    /// Bytes of this table's flat storage, for the memory census.
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        self.parent.capacity() * std::mem::size_of::<CheckpointId>()
            + self.delta.capacity() * std::mem::size_of::<SubstId>()
    }

    #[must_use]
    pub fn new() -> Checkpoints {
        Checkpoints {
            parent: vec![CheckpointId::ROOT],
            delta: vec![id_s()],
        }
    }

    /// Create a checkpoint for a context reached from `parent` by `delta`.
    ///
    /// `delta` must satisfy `Γ_new ⊢ delta : Γ_parent`, i.e. it maps terms
    /// valid at `parent` into the new context.  For a context *extension* by
    /// `n` binders that is `raiseS n`, which is why [`add_context_tele`] can
    /// build it in O(1) regardless of how many checkpoints are live.
    ///
    /// O(1).  Upstream is O(number of live checkpoints).
    pub fn push(&mut self, parent: CheckpointId, delta: SubstId) -> CheckpointId {
        let id = CheckpointId(self.parent.len() as u32);
        self.parent.push(parent);
        self.delta.push(delta);
        id
    }

    /// Undo the most recent [`Checkpoints::push`].  Used by the journal.
    pub fn pop(&mut self) {
        if self.parent.len() > 1 {
            self.parent.pop();
            self.delta.pop();
        }
    }

    /// The parent and relative substitution of checkpoint `c`.
    #[must_use]
    pub fn entry(&self, c: CheckpointId) -> Option<(CheckpointId, SubstId)> {
        let i = c.0 as usize;
        Some((*self.parent.get(i)?, *self.delta.get(i)?))
    }

    /// `n` when the substitution from `ancestor` to its descendant `c` is
    /// `Wk n IdS` because every step between them is one (a pure context
    /// extension by `n` variables); `None` otherwise.
    #[must_use]
    pub fn pure_extension(
        &self,
        terms: &crate::syntax_internal::Terms,
        ancestor: CheckpointId,
        mut c: CheckpointId,
    ) -> Option<u32> {
        let mut n = 0u32;
        while c != ancestor {
            if c == CheckpointId::ROOT {
                return None;
            }
            match terms.subst(self.delta[c.0 as usize]) {
                crate::syntax_internal::Subst::IdS => {}
                crate::syntax_internal::Subst::Wk { n: k, tail } if tail == SubstId::ID => n += k,
                _ => return None,
            }
            c = self.parent[c.0 as usize];
        }
        Some(n)
    }

    /// How many checkpoints exist.
    #[must_use]
    pub fn len(&self) -> usize {
        self.parent.len()
    }

    /// The first checkpoint whose substitution still holds a scratch handle
    /// at or above the promotion floor (`arena-paranoia`'s truncation check).
    #[must_use]
    pub fn first_young(&self, terms: &crate::syntax_internal::Terms) -> Option<(usize, SubstId)> {
        (1..self.delta.len())
            .find(|&i| crate::promote_state::subst_is_scratch(terms, self.delta[i]))
            .map(|i| (i, self.delta[i]))
    }

    /// Promote the substitutions of every checkpoint created since `from`.
    pub fn promote_since(&mut self, terms: &mut crate::syntax_internal::Terms, from: u32) {
        for i in (from as usize).max(1)..self.delta.len() {
            self.delta[i] = crate::promote_state::subst(terms, self.delta[i]);
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.parent.len() <= 1
    }

    /// Is `ancestor` on the path from `c` to the root?
    #[must_use]
    pub fn is_ancestor(&self, ancestor: CheckpointId, mut c: CheckpointId) -> bool {
        loop {
            if c == ancestor {
                return true;
            }
            if c == CheckpointId::ROOT {
                return false;
            }
            c = self.parent[c.0 as usize];
        }
    }

    /// The deepest checkpoint that is an ancestor-or-equal of both `a` and
    /// `b`.
    ///
    /// # This is upstream's `unwindModuleCheckpointsOnto`, computed instead of
    /// maintained
    ///
    /// `stModuleCheckpoints` maps a module to the checkpoint it was declared
    /// at, and `Monad/Context.hs`'s `checkpoint` *rewrites* that map every
    /// time a checkpoint leaves scope:
    ///
    /// ```text
    /// -- Set the checkpoint for introduced modules to the old checkpoint when
    /// -- the new one goes out of scope.
    /// unwindModuleCheckpointsOnto old oldChkpts
    /// ```
    ///
    /// It has to, because `envCheckpoints` is a map of the *live* checkpoints
    /// only, so a module whose own checkpoint has gone out of scope would
    /// otherwise become unreachable — and then `moduleParamsToApply` would
    /// silently return `[]` and a name from a sibling module would be used
    /// with none of its parameters applied.
    ///
    /// Here the checkpoint tree is persistent and every checkpoint that was
    /// ever created is still addressable, so the rewriting is unnecessary:
    /// moving a module's checkpoint to its parent, repeatedly, until it is an
    /// ancestor of where we are standing, lands on exactly this common
    /// ancestor.  The result is identical and nothing has to be rewritten.
    ///
    /// The `ROOT` is an ancestor of everything, so this is total.
    #[must_use]
    pub fn common_ancestor(&self, a: CheckpointId, b: CheckpointId) -> CheckpointId {
        // Depth-equalise, then walk in lockstep.  O(depth), no allocation.
        let depth = |mut c: CheckpointId| {
            let mut d = 0u32;
            while c != CheckpointId::ROOT {
                c = self.parent[c.0 as usize];
                d += 1;
            }
            d
        };
        let (mut a, mut b) = (a, b);
        let (mut da, mut db) = (depth(a), depth(b));
        while da > db {
            a = self.parent[a.0 as usize];
            da -= 1;
        }
        while db > da {
            b = self.parent[b.0 as usize];
            db -= 1;
        }
        while a != b {
            a = self.parent[a.0 as usize];
            b = self.parent[b.0 as usize];
        }
        a
    }

    /// `checkpointSubstitution'`: the substitution from context `from` to
    /// context `current`, i.e. `Γ_current ⊢ ρ : Γ_from`.
    ///
    /// `None` when `from` is not an ancestor of `current`, which is upstream's
    /// `Nothing` case (`checkpointSubstitution'` is a partial map lookup, and
    /// `checkpointSubstitution` turns the miss into `__IMPOSSIBLE__`).
    ///
    /// O(depth between the two), with no allocation when they are equal — and
    /// they are equal on the overwhelming majority of calls, because almost
    /// everything asks about the checkpoint it is standing in.
    pub fn substitution_from(
        &self,
        terms: &mut Terms,
        tier: Tier,
        from: CheckpointId,
        current: CheckpointId,
    ) -> Option<SubstId> {
        if from == current {
            return Some(id_s());
        }
        // Walk from `current` up to `from`, composing the deltas.  Each step
        // has `Γ_c ⊢ delta[c] : Γ_{parent[c]}` and we already hold
        // `Γ_current ⊢ acc : Γ_c`, so the composite is
        // `Γ_current ⊢ composeS acc delta[c] : Γ_{parent[c]}`.
        let mut acc = id_s();
        let mut c = current;
        while c != from {
            if c == CheckpointId::ROOT {
                return None;
            }
            let d = self.delta[c.0 as usize];
            acc = compose_subst(terms, tier, acc, d);
            c = self.parent[c.0 as usize];
        }
        Some(acc)
    }
}

/* -------------------------------------------------------------------------- */
/* Extending the context                                                      */
/* -------------------------------------------------------------------------- */

impl TCState {
    /// `checkpoint sub k`'s state half: allocate a checkpoint.
    ///
    /// O(1), and journaled so that a rolled-back speculative branch does not
    /// leave the tree longer than it found it.
    pub fn new_checkpoint(&mut self, parent: CheckpointId, delta: SubstId) -> CheckpointId {
        self.note_checkpoint_added();
        self.checkpoints.push(parent, delta)
    }
}

impl Tc<'_> {
    /// `addContext`: enter a scope with one more variable.
    ///
    /// Prefer [`Tc::add_context_tele`] for a whole telescope; entering `n`
    /// binders one at a time creates `n` checkpoints, which is the quadratic
    /// cost the module header describes.
    pub fn add_context<R>(&mut self, e: CxEntry, k: impl FnOnce(&mut Self) -> R) -> R {
        self.add_context_tele_raw(&[e], k)
    }

    /// `addContextTele`: enter a scope with a whole telescope's worth of
    /// variables, in **one** checkpoint.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's `AddContext Telescope` instance is
    ///
    /// ```haskell
    /// addContext tel ret = loop tel where
    ///   loop EmptyTel          = ret
    ///   loop (ExtendTel t tel) = underAbstraction' id t tel loop
    /// ```
    ///
    /// i.e. `n` nested `underAbstraction'`, each of which calls `checkpoint`,
    /// each of which re-substitutes every live checkpoint.  This builds the
    /// extension and a single `raiseS n` instead, and with the
    /// relative-delta representation of [`Checkpoints`] the remaining cost is
    /// one `Wk` node.
    pub fn add_context_tele<R>(
        &mut self,
        tel: &Telescope,
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let entries: Vec<CxEntry> = tel
            .entries
            .iter()
            .map(|e| CxEntry {
                name: e.name,
                dom: e.dom,
            })
            .collect();
        self.add_context_tele_raw(&entries, k)
    }

    /// `addContext (xs, dom)`: enter a run of binders that all share one
    /// [`Dom`](crate::syntax_internal::Dom), in one checkpoint.
    ///
    /// The entries are outermost-first, so the *last* one is `var 0` — which
    /// is upstream's `AddContext ([Name], Dom Type)` instance, and what
    /// `Rules/Builtin.hs`'s `verify'` relies on when it says `m = var 0` for
    /// `xs = ["n","m"]`.  **Precondition**: the shared `Dom` is closed, or the
    /// later binders would need it raised.
    pub fn add_context_entries<R>(
        &mut self,
        entries: &[CxEntry],
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.add_context_tele_raw(entries, k)
    }

    fn add_context_tele_raw<R>(
        &mut self,
        entries: &[CxEntry],
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        if entries.is_empty() {
            return k(self);
        }
        // One substitution and one checkpoint for the whole extension.
        let n = entries.len() as u32;
        let delta = raise_s(&mut self.st.terms, n);
        let cp = self
            .st
            .new_checkpoint(self.env.current_checkpoint, delta);
        self.scoped(
            |env| {
                for e in entries {
                    env.context.push(*e);
                }
                env.current_checkpoint = cp;
            },
            k,
        )
    }

    /// `getContextTelescope`.
    #[must_use]
    pub fn context_telescope(&self) -> Telescope {
        self.env.context.to_telescope()
    }

    /// `unsafeInTopContext`: run `k` with the context emptied.
    ///
    /// ```haskell
    /// -- | Change to top (=empty) context, but don't update the checkpoints.
    /// --   Totally not safe!
    /// unsafeInTopContext cont =
    ///   locallyScope scopeLocals (const []) $
    ///     unsafeModifyContext (const CxEmpty) cont
    /// ```
    ///
    /// # When this is the *right* thing rather than the unsafe thing
    ///
    /// Upstream's name is a warning that the checkpoints are left pointing at
    /// contexts that are no longer there, so anything `k` does with a term
    /// from the old context is nonsense.  It is nevertheless what
    /// `Coverage.hs`'s `coverageCheck` and `Rules/Def.hs`'s `compileClauses`
    /// do, and correctly: they work on a definition's *absolute* type and its
    /// clause telescopes, which are closed — `clauseTel` already contains the
    /// module parameters — so the ambient context is not merely unnecessary,
    /// it is a second copy of the same binders sitting underneath, and leaving
    /// it there is what makes a de Bruijn index ambiguous.
    ///
    /// The checkpoint goes back to the root along with the context, which is
    /// upstream's `locallyTC eCurrentCheckpoint (const 0)` in the *safe*
    /// `inTopContext`; keeping the old one would leave
    /// [`Checkpoints::substitution_from`] describing a context that is not the
    /// one we are in.  `envLetBindings` goes too, for the same reason it does
    /// upstream: a `let` value is a term in the old context.
    ///
    /// `stModuleCheckpoints` is *not* cleared — it is state, not environment,
    /// and this port has no scoped-state combinator for it.  Upstream clears
    /// it so that `moduleParamsToApply` misses and returns `[]` (issue #4383).
    /// [`crate::rules::decl::module_params_to_apply`] reaches the same answer
    /// from the context instead: with no variables in scope there are no
    /// module parameters to name, and it short-circuits.
    pub fn in_top_context<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        self.scoped(
            |e| {
                e.context = Context::empty();
                e.current_checkpoint = CheckpointId::ROOT;
                e.let_bindings = None;
                e.vars = None;
                if !e.cold.in_top_context {
                    std::rc::Rc::make_mut(&mut e.cold).in_top_context = true;
                }
            },
            k,
        )
    }

    /// Intern the current context, for storing in a [`crate::monad::base::Closure`].
    pub fn intern_context(&mut self) -> ContextId {
        let cx = self.env.context.clone();
        self.st.contexts.intern(&cx)
    }

    /// `checkpointSubstitution`: the substitution from `from` to here.
    ///
    /// Upstream turns a miss into `__IMPOSSIBLE__`; so do we, via
    /// [`crate::monad::base::impossible`].
    pub fn checkpoint_substitution(&mut self, from: CheckpointId) -> TCM<SubstId> {
        let current = self.env.current_checkpoint;
        match self.st.checkpoints.substitution_from(
            &mut self.st.terms,
            Tier::Scratch,
            from,
            current,
        ) {
            Some(s) => Ok(s),
            None => crate::monad::base::impossible(),
        }
    }

    /// `checkpointSubstitution'`: the same, but a miss is not an error.
    pub fn checkpoint_substitution_opt(&mut self, from: CheckpointId) -> Option<SubstId> {
        let current = self.env.current_checkpoint;
        self.st
            .checkpoints
            .substitution_from(&mut self.st.terms, Tier::Scratch, from, current)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::substitute::{apply_subst_term, parallel_s};
    use crate::syntax_internal::{Dom, NamedNameId, Subst, Term, Type, Univ};
    use agda_syntax::common::default_arg_info;

    fn a_dom(st: &mut TCState) -> DomId {
        let info = st.terms.intern_arg_info(default_arg_info());
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let value = st.terms.sort_term(Tier::Persistent, s);
        st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value,
            },
        )
    }

    fn sym(i: u32) -> Symbol {
        Symbol::from_index(i)
    }

    #[test]
    fn context_push_is_shared_and_length_is_constant_time() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let mut cx = Context::empty();
        assert_eq!(cx.len(), 0);
        for k in 0..50 {
            cx.push(CxEntry { name: sym(k), dom: d });
        }
        assert_eq!(cx.len(), 50);
        // Cloning is a refcount bump, and the clone shares the whole spine.
        let cx2 = cx.clone();
        assert_eq!(cx2.len(), 50);
        // Index 0 is the innermost binder.
        assert_eq!(cx.lookup(0).unwrap().name, sym(49));
        assert_eq!(cx.lookup(49).unwrap().name, sym(0));
        assert!(cx.lookup(50).is_none());
    }

    #[test]
    fn context_telescope_is_outermost_first() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let mut cx = Context::empty();
        for k in 0..3 {
            cx.push(CxEntry { name: sym(k), dom: d });
        }
        let tel = cx.to_telescope();
        let names: Vec<u32> = tel.entries.iter().map(|e| e.name.index()).collect();
        assert_eq!(names, vec![0, 1, 2]);
    }

    #[test]
    fn interned_contexts_share_prefixes() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let a = st.contexts.extend(ContextId::EMPTY, CxEntry { name: sym(0), dom: d });
        let b1 = st.contexts.extend(a, CxEntry { name: sym(1), dom: d });
        let b2 = st.contexts.extend(a, CxEntry { name: sym(1), dom: d });
        assert_eq!(b1, b2, "the same extension of the same context is one id");
        let c = st.contexts.extend(a, CxEntry { name: sym(2), dom: d });
        assert_ne!(b1, c);
        assert_eq!(st.contexts.len(b1), 2);
        assert_eq!(st.contexts.entries(b1)[0].name, sym(1));
    }

    /// The headline fix: **one** checkpoint per telescope, not one per binder.
    #[test]
    fn a_telescope_creates_one_checkpoint() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let tel = Tele {
            entries: (0..20)
                .map(|k| TeleEntry { name: sym(k), dom: d })
                .collect(),
        };
        let before = st.checkpoints.len();
        let mut tc = Tc::new(&mut st);
        tc.add_context_tele(&tel, |tc| {
            assert_eq!(tc.env.context.len(), 20);
        });
        assert_eq!(
            st.checkpoints.len() - before,
            1,
            "entering a 20-entry telescope must create one checkpoint, not 20"
        );
    }

    /// And creating a checkpoint must not touch the ones already live, which
    /// is the `fmap (applySubst sub)` upstream pays.
    #[test]
    fn creating_a_checkpoint_is_constant_time() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let tel = Tele {
            entries: vec![TeleEntry { name: sym(0), dom: d }],
        };

        // Build 200 nested checkpoints, then measure what the 201st costs.
        let mut cps = Vec::new();
        let mut cp = CheckpointId::ROOT;
        for _ in 0..200 {
            let delta = raise_s(&mut st.terms, 1);
            cp = st.checkpoints.push(cp, delta);
            cps.push(cp);
        }
        let substs_before = st.terms.subst_count();
        let mut tc = Tc::new(&mut st);
        tc.env.current_checkpoint = cp;
        tc.add_context_tele(&tel, |_| {});
        let cost = st.terms.subst_count() - substs_before;
        assert!(
            cost <= 2,
            "a new checkpoint cost {cost} substitution nodes with 200 live; \
             it must be O(1) — the relative-delta representation exists for this"
        );
    }

    /// `substitution_from` must reproduce upstream's `checkpointSubstitution`:
    /// composing the relative deltas gives the same map as upstream's eagerly
    /// maintained absolute one.
    #[test]
    fn relative_deltas_compose_to_the_absolute_substitution() {
        let mut st = TCState::new();
        // Three nested extensions by one binder each.
        let d1 = raise_s(&mut st.terms, 1);
        let c1 = st.checkpoints.push(CheckpointId::ROOT, d1);
        let d2 = raise_s(&mut st.terms, 1);
        let c2 = st.checkpoints.push(c1, d2);
        let d3 = raise_s(&mut st.terms, 1);
        let c3 = st.checkpoints.push(c2, d3);

        // From the root to c3 the composite must be `raiseS 3`: a term valid
        // in the outermost context needs all three binders skipped.
        let rho = st
            .checkpoints
            .substitution_from(&mut st.terms, Tier::Scratch, CheckpointId::ROOT, c3)
            .expect("root is an ancestor");
        let v0 = st.terms.var(Tier::Scratch, 0, &[]);
        let out = apply_subst_term(&mut st.terms, Tier::Scratch, rho, v0);
        match st.terms.view(out) {
            Term::Var(i, _) => assert_eq!(i, 3, "root-to-c3 must be raiseS 3"),
            other => panic!("expected Var 3, got {other:?}"),
        }

        // And an intermediate hop is the right prefix.
        let rho = st
            .checkpoints
            .substitution_from(&mut st.terms, Tier::Scratch, c1, c3)
            .unwrap();
        let out = apply_subst_term(&mut st.terms, Tier::Scratch, rho, v0);
        match st.terms.view(out) {
            Term::Var(i, _) => assert_eq!(i, 2, "c1-to-c3 must be raiseS 2"),
            other => panic!("expected Var 2, got {other:?}"),
        }
    }

    #[test]
    fn substitution_to_self_is_the_identity_and_free() {
        let mut st = TCState::new();
        let before = st.terms.subst_count();
        let s = st
            .checkpoints
            .substitution_from(
                &mut st.terms,
                Tier::Scratch,
                CheckpointId::ROOT,
                CheckpointId::ROOT,
            )
            .unwrap();
        assert_eq!(s, id_s());
        assert_eq!(st.terms.subst_count(), before);
    }

    #[test]
    fn a_non_ancestor_checkpoint_has_no_substitution() {
        let mut st = TCState::new();
        let d1 = raise_s(&mut st.terms, 1);
        let a = st.checkpoints.push(CheckpointId::ROOT, d1);
        let d2 = raise_s(&mut st.terms, 1);
        let b = st.checkpoints.push(CheckpointId::ROOT, d2);
        assert!(st.checkpoints.is_ancestor(CheckpointId::ROOT, a));
        assert!(!st.checkpoints.is_ancestor(a, b));
        assert!(st
            .checkpoints
            .substitution_from(&mut st.terms, Tier::Scratch, a, b)
            .is_none());
    }

    /// A non-`raiseS` delta — the refined-parameter case — must compose too.
    #[test]
    fn refinement_deltas_compose() {
        let mut st = TCState::new();
        let u = st.terms.var(Tier::Persistent, 0, &[]);
        // A checkpoint reached by a substitution that replaces variable 0.
        let refine = parallel_s(&mut st.terms, &[u]);
        let a = st.checkpoints.push(CheckpointId::ROOT, refine);
        let d = raise_s(&mut st.terms, 2);
        let b = st.checkpoints.push(a, d);

        let rho = st
            .checkpoints
            .substitution_from(&mut st.terms, Tier::Scratch, CheckpointId::ROOT, b)
            .unwrap();
        // composeS (raiseS 2) refine, applied to Var 0, must be
        // applySubst (raiseS 2) (applySubst refine (Var 0)) = raise 2 u.
        let v0 = st.terms.var(Tier::Scratch, 0, &[]);
        let composed = apply_subst_term(&mut st.terms, Tier::Scratch, rho, v0);

        let stepwise = {
            let x = apply_subst_term(&mut st.terms, Tier::Scratch, refine, v0);
            apply_subst_term(&mut st.terms, Tier::Scratch, d, x)
        };
        let l = st.terms.promote(composed);
        let r = st.terms.promote(stepwise);
        assert_eq!(l.get(), r.get());
        assert_ne!(rho, id_s());
        let _ = Subst::IdS;
    }

    #[test]
    fn the_environment_restores_on_the_way_out() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let tel = Tele {
            entries: vec![TeleEntry { name: sym(0), dom: d }],
        };
        let mut tc = Tc::new(&mut st);
        let cp0 = tc.env.current_checkpoint;
        assert_eq!(tc.env.context.len(), 0);
        tc.add_context_tele(&tel, |tc| {
            assert_eq!(tc.env.context.len(), 1);
            assert_ne!(tc.env.current_checkpoint, cp0);
        });
        assert_eq!(tc.env.context.len(), 0, "the context must be restored");
        assert_eq!(tc.env.current_checkpoint, cp0);
    }

    #[test]
    fn checkpoint_creation_rolls_back() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let tel = Tele {
            entries: vec![TeleEntry { name: sym(0), dom: d }],
        };
        let before = st.checkpoints.len();
        let mark = st.undo_mark();
        {
            let mut tc = Tc::new(&mut st);
            tc.add_context_tele(&tel, |_| {});
        }
        assert_eq!(st.checkpoints.len(), before + 1);
        st.rollback(mark);
        assert_eq!(
            st.checkpoints.len(),
            before,
            "a speculative branch must not leave a checkpoint behind"
        );
    }

    /// `common_ancestor` is `unwindModuleCheckpointsOnto` in closed form.
    ///
    /// The tree built here is the shape of `module P (A : Set) where module Q
    /// (B : Set) where …` followed by a declaration back at `P`'s level:
    ///
    /// ```text
    ///   ROOT ── p ── q          (q is Q's checkpoint, out of scope at p)
    ///            └── r          (r is where the later declaration stands)
    /// ```
    #[test]
    fn the_common_ancestor_is_the_checkpoint_a_module_unwinds_onto() {
        let mut st = TCState::new();
        let d = id_s();
        let p = st.checkpoints.push(CheckpointId::ROOT, d);
        let q = st.checkpoints.push(p, d);
        let r = st.checkpoints.push(p, d);

        // Standing *at* a checkpoint, or below it: no unwinding.
        assert_eq!(st.checkpoints.common_ancestor(p, p), p);
        assert_eq!(st.checkpoints.common_ancestor(p, q), p);
        assert_eq!(st.checkpoints.common_ancestor(p, r), p);
        // Standing on a sibling branch: `q` unwinds onto `p`, which is exactly
        // where upstream's `checkpoint` re-registers `Q` when `q` leaves
        // scope.  Answering `ROOT` here would drop `P`'s parameters as well.
        assert_eq!(st.checkpoints.common_ancestor(q, r), p);
        assert_eq!(st.checkpoints.common_ancestor(r, q), p);
        // Everything meets at the root.
        assert_eq!(
            st.checkpoints.common_ancestor(q, CheckpointId::ROOT),
            CheckpointId::ROOT
        );
    }

    /// `Type` is unused here but keeps the import honest about what a context
    /// entry means.
    #[test]
    fn context_entries_carry_types() {
        let mut st = TCState::new();
        let d = a_dom(&mut st);
        let dom = *st.terms.dom(d);
        let _: Type = dom.as_type();
    }
}
