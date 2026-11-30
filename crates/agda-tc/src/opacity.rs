//! Which definitions may be *looked into* from here: `abstract` and `opaque`.
//!
//! | upstream | here |
//! |---|---|
//! | `isAccessibleDef` (`TypeChecking/Opacity.hs:150`) | [`is_accessible_def`] |
//! | `defaultGetConstInfo`'s `mkAbs` (`Monad/Signature.hs:1174`) | [`get_const_info`] |
//! | `alwaysMakeAbstract` (`Monad/Signature.hs:1527`) | [`always_make_abstract`] |
//! | `defAbstract` / `defOpaque` (`Monad/Base.hs:3879`, `:3892`) | [`def_abstract`] / [`def_opaque`] |
//! | `inAbstractMode` / `inConcreteMode` / `ignoreAbstractMode` (`Monad/Signature.hs:1553`) | [`in_abstract_mode`] / [`in_concrete_mode`] / [`ignore_abstract_mode`] |
//! | `inConcreteOrAbstractMode` (`Monad/Signature.hs:1580`) | [`in_concrete_or_abstract_mode`] |
//!
//! # What "abstract" means, operationally
//!
//! The signature stores every definition *as checked*: an `abstract`
//! function has its clauses, an `abstract` data type its constructors.
//! Hiding happens on the way **out**: upstream's `getConstInfo` asks
//! `isAccessibleDef` and, when the answer is no, hands back
//! `alwaysMakeAbstract d` — the same definition with its `theDef` wrapped in
//! [`Defn::AbstractDefn`] (and no positivity or polarity information), or
//! `SigAbstract` for a constructor.  Every consumer that matches on
//! `Defn::Function` / `Defn::Datatype` / `Defn::Record` then simply fails to
//! match and does what it does for something it cannot see into: the
//! reducer does not unfold, the coverage checker reports `SplitOnAbstract`,
//! the record machinery does not eta-expand.
//!
//! **That is why this is a soundness module.**  A consumer that reads the
//! signature *without* going through [`get_const_info`] sees the definition
//! as if it were transparent, and that is exactly the wrong accept the
//! `abstract` keyword exists to prevent (`Fail/Abstract`, `Fail/Issue546`:
//! `Answer` unfolding to `Bool` outside its block).  The raw reader,
//! [`TCState::definition`], is therefore upstream's `ignoreAbstractMode $
//! getConstInfo` and nothing else; every call site that upstream does *not*
//! wrap in `ignoreAbstractMode` must come through here.
//!
//! # `AbstractMode`, and the one place this port has no current module
//!
//! In `AbstractMode` an abstract definition is visible from its own module
//! and from that module's children (`isLeChildModuleOf`, after dropping
//! trailing anonymous `_` modules from both sides).  `agda-cli`'s import
//! seeding checks an imported module's declarations with no current module
//! at all (`TCEnv::cold.current_module == None`); upstream's initial
//! `envCurrentModule` is `noModuleName`, the empty name, and that is what
//! `None` is read as here.  The empty name is a child of nothing but itself,
//! so an abstract definition is *hidden* from such a check — the
//! over-rejecting direction: a seeded abstract body that needs to see its
//! own abstract siblings fails, is skipped, and a use of it in the importer
//! reaches `no_such_def`.

use std::borrow::Cow;

use agda_syntax::abstract_syntax::name::ModuleName;

use crate::monad::base::{AbstractMode, RedEnv, TCEnv, Tc};
use crate::monad::state::{DefId, Definition, Defn, IsAbstract, IsOpaque, TCState};

/// `defAbstract` (`Monad/Base.hs:3879`).
#[must_use]
pub fn def_abstract(def: &Definition) -> IsAbstract {
    defn_abstract(&def.the_def)
}

/// `defAbstract`, on the `Defn` alone.
#[must_use]
pub fn defn_abstract(d: &Defn) -> IsAbstract {
    match d {
        Defn::Axiom { .. } | Defn::DataOrRecSig { .. } | Defn::GeneralizableVar { .. } => {
            IsAbstract::ConcreteDef
        }
        Defn::AbstractDefn(_) => IsAbstract::AbstractDef,
        Defn::Function(f) => f.abstr,
        Defn::Datatype(d) => d.abstr,
        Defn::Record(r) => r.abstr,
        Defn::Constructor(c) => c.abstr,
        // `PrimitiveSortDefn _ -> ConcreteDef` is folded into `Primitive`
        // here; a primitive sort is built with `ConcreteDef`.
        Defn::Primitive(p) => p.abstr,
    }
}

/// `defOpaque` (`Monad/Base.hs:3892`).
#[must_use]
pub fn def_opaque(def: &Definition) -> IsOpaque {
    match &def.the_def {
        // "These two can be opaque:"
        Defn::Function(f) => f.opaque,
        Defn::Primitive(p) => p.opaque,
        // "Doesn't matter whether or not it's opaque", "Concreteness is
        // orthogonal to opacity", "None of these are supported in opaque
        // blocks".
        Defn::Axiom { .. }
        | Defn::AbstractDefn(_)
        | Defn::DataOrRecSig { .. }
        | Defn::GeneralizableVar { .. }
        | Defn::Datatype(_)
        | Defn::Record(_)
        | Defn::Constructor(_) => IsOpaque::TransparentDef,
    }
}

/// `dropAnon (MName ms) = MName $ List.dropWhileEnd isNoName ms`.
fn drop_anon(m: &ModuleName) -> ModuleName {
    let mut ns = m.to_list().to_vec();
    while ns.last().is_some_and(|n| n.is_null()) {
        ns.pop();
    }
    ModuleName::from_list(ns)
}

/// `isAccessibleDef` (`TypeChecking/Opacity.hs:150`): may the definition
/// *step* here?
///
/// ```haskell
/// isAccessibleDef env state defn
///   | (env ^. eAbstractMode) == IgnoreAbstractMode = True
/// isAccessibleDef env state defn =
///   let concretise def = case env ^. eAbstractMode of
///         ConcreteMode       -> def
///         IgnoreAbstractMode -> ConcreteDef
///         AbstractMode -> let
///             dropLastModule (MName ms) = MName $ initWithDefault __IMPOSSIBLE__ ms
///             dropAnon       (MName ms) = MName $ List.dropWhileEnd isNoName ms
///             current = dropAnon $ env ^. eCurrentModule
///             modname = case theDef defn of
///               Constructor{} -> dropAnon $ dropLastModule $ qnameModule $ defName defn
///               _             -> dropAnon $ qnameModule $ defName defn
///          in if current `isLeChildModuleOf` modname then ConcreteDef else def
///       clarify def = case env ^. eCurrentOpaqueId of
///         Just oid -> let block = … ; okay = defName defn `HashSet.member` opaqueUnfolding block
///                     in if okay then TransparentDef else def
///         Nothing -> def
///       plainDef = defAbstract defn == ConcreteDef && defOpaque defn == TransparentDef
///   in plainDef
///   || ( concretise (defAbstract defn) == ConcreteDef
///     && clarify    (defOpaque defn)   == TransparentDef)
/// ```
#[must_use]
pub fn is_accessible_def(env: &TCEnv, st: &TCState, def: &Definition) -> bool {
    is_accessible_def_in(RedEnv::of(env), st, def)
}

/// [`is_accessible_def`] against an explicit [`RedEnv`] rather than the
/// current environment — for a pass that holds only `&TCState` and answers
/// for several definitions in turn (the positivity analyser).
#[must_use]
pub fn is_accessible_def_in(red: RedEnv, st: &TCState, def: &Definition) -> bool {
    let mode = red.abstract_mode;
    if mode == AbstractMode::IgnoreAbstractMode {
        return true;
    }
    let abs = def_abstract(def);
    let opq = def_opaque(def);
    // `plainDef`: short-circuit the module comparison for vanilla definitions.
    if abs == IsAbstract::ConcreteDef && opq == IsOpaque::TransparentDef {
        return true;
    }
    let concrete = match abs {
        IsAbstract::ConcreteDef => true,
        IsAbstract::AbstractDef => match mode {
            AbstractMode::ConcreteMode => false,
            AbstractMode::IgnoreAbstractMode => true,
            AbstractMode::AbstractMode => {
                // `None` is upstream's initial `noModuleName`; see the module
                // header.
                let current = match red.current_module {
                    Some(m) => drop_anon(st.side.module(m)),
                    None => ModuleName::from_list(Vec::new()),
                };
                let qmod = &st.terms.qname(def.name).module_name;
                let modname = match &def.the_def {
                    // "Hack to make abstract constructors work properly. The
                    // constructors live in a module with the same name as the
                    // datatype, but for 'abstract' purposes they're
                    // considered to be in the same module as the datatype."
                    Defn::Constructor(_) => {
                        let ns = qmod.to_list();
                        let Some((_, init)) = ns.split_last() else {
                            // `initWithDefault __IMPOSSIBLE__`: a constructor
                            // always lives in its data type's module.  Hide
                            // rather than crash — the over-rejecting answer.
                            return false;
                        };
                        drop_anon(&ModuleName::from_list(init.to_vec()))
                    }
                    _ => drop_anon(qmod),
                };
                current.is_le_child_module_of(&modname)
            }
        },
    };
    concrete && clarify(red, st, def, opq)
}

/// `clarify (defOpaque defn) == TransparentDef`.
fn clarify(red: RedEnv, st: &TCState, def: &Definition, opq: IsOpaque) -> bool {
    match opq {
        IsOpaque::TransparentDef => true,
        IsOpaque::OpaqueDef(_) => match red.current_opaque_id {
            Some(oid) => st.opaque_unfolds(oid, def.name),
            None => false,
        },
    }
}

/// `SigAbstract`: the name is a constructor of a data type that is abstract
/// here.  Upstream's `getConstInfo` turns it into `notInScopeError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SigAbstract;

/// `alwaysMakeAbstract` (`Monad/Signature.hs:1527`).
///
/// ```haskell
/// alwaysMakeAbstract d =
///   do def <- makeAbs $ theDef d
///      pure d { defArgOccurrences = [] -- no positivity info for abstract things!
///             , defPolarity       = [] -- no polarity info for abstract things!
///             , theDef = def }
///   where
///     makeAbs d@Axiom{}            = Just d
///     makeAbs d@DataOrRecSig{}     = Just d
///     makeAbs d@GeneralizableVar{} = Just d
///     makeAbs d@Datatype {} = Just $ AbstractDefn d
///     makeAbs d@Function {} = Just $ AbstractDefn d
///     makeAbs Constructor{} = Nothing
///     makeAbs d@Record{}    = Just $ AbstractDefn d
///     makeAbs Primitive{}   = __IMPOSSIBLE__
///     makeAbs PrimitiveSort{} = __IMPOSSIBLE__
///     makeAbs AbstractDefn{} = __IMPOSSIBLE__
/// ```
///
/// The three `__IMPOSSIBLE__` arms answer `Err(SigAbstract)` here: a hidden
/// primitive cannot be produced by this build's front end (an `abstract`
/// `primitive` is refused before it is checked), and an answer of "not in
/// scope" is the over-rejecting one if it ever is.
pub fn always_make_abstract(d: &Definition) -> Result<Definition, SigAbstract> {
    if matches!(
        d.the_def,
        Defn::Constructor(_) | Defn::Primitive(_) | Defn::AbstractDefn(_)
    ) {
        return Err(SigAbstract);
    }
    let mut out = d.clone();
    let inner = std::mem::replace(
        &mut out.the_def,
        Defn::Axiom {
            constr_transp: false,
        },
    );
    out.the_def = match inner {
        Defn::Datatype(_) | Defn::Function(_) | Defn::Record(_) => {
            Defn::AbstractDefn(Box::new(inner))
        }
        other => other,
    };
    // "no positivity info for abstract things!", "no polarity info for
    // abstract things!"
    out.arg_occurrences = Vec::new();
    out.polarity = Box::new([]);
    Ok(out)
}

/// `getConstInfo'` (`Monad/Signature.hs:1148`, `defaultGetConstInfo`),
/// for a name already resolved to its slot.
///
/// `None` is an undecoded interface slot, as for [`TCState::definition`].
/// `Some(Err(SigAbstract))` is upstream's `Left SigAbstract`.
///
/// Borrows the state and the environment separately, as upstream's
/// `defaultGetConstInfo st env q` does, so that a caller holding `&mut Tc`
/// can pass `&tc.st, &tc.env` and keep the result while it reads other
/// fields.
#[must_use]
pub fn get_const_info<'s>(
    st: &'s TCState,
    env: &TCEnv,
    d: DefId,
) -> Option<Result<Cow<'s, Definition>, SigAbstract>> {
    let def = st.definition(d)?;
    if is_accessible_def(env, st, def) {
        Some(Ok(Cow::Borrowed(def)))
    } else {
        Some(always_make_abstract(def).map(Cow::Owned))
    }
}

/// [`get_const_info`] with `SigAbstract` and an undecoded slot both read as
/// "nothing visible here" — the caller's own `None` arm decides what that
/// means, so a caller whose `None` arm *skips a check* must not use this.
#[must_use]
pub fn visible_def<'s>(st: &'s TCState, env: &TCEnv, d: DefId) -> Option<Cow<'s, Definition>> {
    get_const_info(st, env, d)?.ok()
}

/// `theDef <$> getConstInfo q`, cloned, for a name: `None` when the name has
/// no slot, is undecoded, or is a hidden constructor.
#[must_use]
pub fn visible_defn(st: &TCState, env: &TCEnv, q: crate::syntax_internal::QNameId) -> Option<Defn> {
    let d = st.def_id(q)?;
    visible_def(st, env, d).map(|c| c.the_def.clone())
}

fn with_mode<R>(tc: &mut Tc<'_>, m: AbstractMode, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    if tc.env.cold.abstract_mode == m {
        return k(tc);
    }
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).abstract_mode = m,
        k,
    )
}

/// `inAbstractMode`: abstract definitions of the current module (and its
/// parents) are transparent.
pub fn in_abstract_mode<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    with_mode(tc, AbstractMode::AbstractMode, k)
}

/// `inConcreteMode`: every abstract definition is hidden.
pub fn in_concrete_mode<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    with_mode(tc, AbstractMode::ConcreteMode, k)
}

/// `ignoreAbstractMode`: every abstract (and opaque) definition is
/// transparent.
pub fn ignore_abstract_mode<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    with_mode(tc, AbstractMode::IgnoreAbstractMode, k)
}

/// `localTC (set lensIsAbstract a)`, i.e. `aDefToMode`.
pub fn with_is_abstract<R>(
    tc: &mut Tc<'_>,
    a: IsAbstract,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    match a {
        IsAbstract::AbstractDef => in_abstract_mode(tc, k),
        IsAbstract::ConcreteDef => in_concrete_mode(tc, k),
    }
}

/// `localTC (set eCurrentOpaqueId o)`: `underOpaqueId` / `notUnderOpaque`.
pub fn with_opaque_id<R>(
    tc: &mut Tc<'_>,
    o: Option<u32>,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    if tc.env.cold.current_opaque_id == o {
        return k(tc);
    }
    tc.scoped(
        |e| std::rc::Rc::make_mut(&mut e.cold).current_opaque_id = o,
        k,
    )
}

/* -------------------------------------------------------------------------- */
/* Opaque blocks: stOpaqueBlocks, stOpaqueIds, saturateOpaqueBlocks          */
/* -------------------------------------------------------------------------- */

/// `stOpaqueBlocks` and `stOpaqueIds`, after `saturateOpaqueBlocks`.
///
/// A block is an index into `unfolding`; that index is what
/// [`IsOpaque::OpaqueDef`] and `TCEnv::cold.current_opaque_id` carry.
///
/// **The index is local to this run.**  Upstream's key is the `OpaqueId`
/// itself (a counter and the module's hash), which means the same thing in
/// every run; here it is a position in `unfolding`, which does not.  So an
/// interface never carries the index: it names a block by its `OpaqueId`
/// (see `ids`), and an imported block gets a fresh index when it is installed
/// (`serialise::Decoded::install_into`: upstream's `mergeInterface` unioning
/// `iOpaqueBlocks` / `iOpaqueNames` into `stOpaqueBlocks` / `stOpaqueIds`,
/// `Interaction/Imports.hs:405-406`).
#[derive(Clone, Debug, Default)]
pub struct OpaqueTables {
    /// Per block, its **saturated** `opaqueUnfolding`: what may unfold while
    /// checking a definition of the block.
    pub unfolding: Vec<rustc_hash::FxHashSet<crate::syntax_internal::QNameId>>,
    /// Per block, its `OpaqueId`: the inverse of `index`.
    pub ids: Vec<agda_syntax::common::OpaqueId>,
    /// The scope checker's `OpaqueId` of each block.
    pub index: rustc_hash::FxHashMap<agda_syntax::common::OpaqueId, u32>,
    /// `stOpaqueIds`: the block each opaque name was defined (directly) in,
    /// plus `addBackcopy`'s module-application copies of such names.
    pub names: rustc_hash::FxHashMap<crate::syntax_internal::QNameId, u32>,
}

impl OpaqueTables {
    /// Add a saturated block under a fresh index; returns the index.
    pub fn push_block(
        &mut self,
        id: agda_syntax::common::OpaqueId,
        unfolding: rustc_hash::FxHashSet<crate::syntax_internal::QNameId>,
    ) -> u32 {
        let i = self.unfolding.len() as u32;
        self.unfolding.push(unfolding);
        self.ids.push(id);
        self.index.insert(id, i);
        i
    }
}

/// The index in [`TCState::opaque_blocks`] of the scope checker's `OpaqueId`.
///
/// A block the table does not know is a module whose declarations were
/// checked without [`register_opaque_blocks`]: refused, never guessed.
pub fn opaque_index(
    tc: &mut Tc<'_>,
    o: agda_syntax::common::OpaqueId,
) -> crate::monad::base::TCM<u32> {
    match tc.st.opaque_blocks.index.get(&o) {
        Some(&i) => Ok(i),
        None => Err(crate::monad::base::TCErr::NotImplemented(
            "an opaque definition whose block was never registered \
             (agda_tc::opacity::register_opaque_blocks)",
        )),
    }
}

/// `saturateOpaqueBlocks` (`TypeChecking/Opacity.hs:36`), for the blocks a
/// module's abstract syntax declares.
///
/// Upstream builds `stOpaqueBlocks` while scope checking and saturates it once
/// at the end of the top-level module.  Here the scope checker hands each
/// block over in its `A.UnfoldingDecl` (see that type's note), so this walks
/// the declarations, collects the blocks and the module-application copies
/// (`stCopiedNames`, for `canonise`), and computes the closure in ascending
/// `OpaqueId` order — creation order, which is the dependency order upstream
/// relies on: a block can only name definitions, and inherit from parents,
/// that were scope-checked before it.
///
/// ```haskell
/// computeClosure canonise blocks names (block:xs) = do
///   let transitive prenom accum = fromMaybe (yell prenom accum) $ do
///         let nm = canonise prenom
///         id    <- Map.lookup nm names
///         block <- Map.lookup id blocks
///         pure . pure $ HashSet.union (opaqueUnfolding block) accum
///   closed <- foldrM transitive
///     (  opaqueDecls block
///     <> foldMap opaqueUnfolding (opaqueParent block >>= flip Map.lookup blocks))
///     (opaqueUnfolding block)
///   …
///   names' = HashSet.foldr (\name -> Map.insert name (opaqueId block)) names (opaqueDecls block)
/// ```
///
/// `yell` is the `UnfoldTransparentName` warning: the name contributes
/// nothing, and the warning is raised at the name.
///
/// `addBackcopy` (associating copies with their original's block, for
/// *importers* that cannot canonicalise this module's names) is done at the
/// end: the canonicalisation table is this module's alone, as upstream's.
///
/// Iterative over the declaration tree: nesting is user-controlled.
pub fn register_opaque_blocks(st: &mut TCState, ds: &[agda_syntax::abstract_syntax::Declaration]) {
    use agda_syntax::abstract_syntax as a;
    let mut blocks: Vec<&a::decl::UnfoldingDecl> = Vec::new();
    let mut stack: Vec<&a::Declaration> = ds.iter().rev().collect();
    let mut clauses: Vec<&a::Clause> = Vec::new();
    // This module's module-application copies, (copy, original), for
    // `addBackcopy` below.
    let mut copies: Vec<(&a::name::QName, &a::name::QName)> = Vec::new();
    // `stCopiedNames`, as far as `canonise` needs it: this module's
    // module-application copies, copy to original.  Upstream's table is part
    // of the state of the module being checked (a fresh `TCState` per
    // module), so a copy made in an imported module is not in it; an
    // importer reaches such a copy's block through the imported module's
    // `addBackcopy` entries in `stOpaqueIds` instead (below).  It used to
    // live in the run-wide `OpaqueTables` and keep every copy of every module
    // of the cone -- two whole `QName`s per copy, the largest single table
    // the type checker kept across modules (TypeTopology).
    let mut canonical: rustc_hash::FxHashMap<&a::name::QName, &a::name::QName> =
        rustc_hash::FxHashMap::default();
    loop {
        if let Some(c) = clauses.pop() {
            match &c.rhs {
                a::RHS::RHS(_) | a::RHS::AbsurdRHS => {}
                a::RHS::WithRHS(w) => clauses.extend(w.clauses.iter()),
                a::RHS::RewriteRHS(w) => {
                    if let a::RHS::WithRHS(w2) = &w.rhs {
                        clauses.extend(w2.clauses.iter());
                    }
                    if let Some(d) = &w.where_decls.decls {
                        stack.push(d);
                    }
                }
            }
            if let Some(d) = &c.where_decls.decls {
                stack.push(d);
            }
            continue;
        }
        let Some(d) = stack.pop() else { break };
        match d {
            a::Declaration::UnfoldingDecl(u) => blocks.push(u),
            a::Declaration::Mutual(m) => stack.extend(m.decls.iter().rev()),
            a::Declaration::Section(s) => {
                // A `let module M = N args` / `let open N args` in a module
                // telescope is copied by `applySection` exactly like an
                // `A.Apply`, and upstream's `stCopiedNames` records it the
                // same way: the module body may name the copies in an
                // `unfolding` clause (test/Succeed/Issue6745).
                for b in s.telescope.telescope.iter() {
                    if let a::TypedBinding::TLet(l) = b {
                        for lb in l.bindings.iter() {
                            if let a::LetBinding::LetApply(ap) = lb {
                                for (old, news) in &ap.copy_info.names {
                                    for new in news.iter() {
                                        canonical.insert(new, old);
                                    }
                                }
                            }
                        }
                    }
                }
                stack.extend(s.decls.iter().rev())
            }
            a::Declaration::ScopedDecl(s) => stack.extend(s.decls.iter().rev()),
            a::Declaration::RecDef(r) => stack.extend(r.decls.iter().rev()),
            a::Declaration::FunDef(f) => clauses.extend(f.clauses.iter()),
            a::Declaration::Apply(ap) => {
                for (old, news) in &ap.copy_info.names {
                    for new in news.iter() {
                        canonical.insert(new, old);
                        copies.push((new, old));
                    }
                }
            }
            _ => {}
        }
    }
    blocks.sort_by_key(|b| b.id);

    for b in blocks {
        if st.opaque_blocks.index.contains_key(&b.id) {
            continue;
        }
        let mut closed: rustc_hash::FxHashSet<crate::syntax_internal::QNameId> =
            rustc_hash::FxHashSet::default();
        // `opaqueDecls block`.
        for q in b.decls.iter() {
            closed.insert(st.terms.intern_qname(q.clone()));
        }
        // `foldMap opaqueUnfolding (opaqueParent block >>= flip Map.lookup blocks)`.
        if let Some(p) = b.parent.and_then(|p| st.opaque_blocks.index.get(&p).copied()) {
            let parent = st.opaque_blocks.unfolding[p as usize].clone();
            closed.extend(parent);
        }
        // `foldrM transitive … (opaqueUnfolding block)`.
        for prenom in b.names.iter() {
            // `canonise`; a copy of a copy is followed to the original, with a
            // bound because the table is user-shaped.
            let mut nm = prenom;
            for _ in 0..64 {
                match canonical.get(nm) {
                    Some(o) if *o != nm => nm = o,
                    _ => break,
                }
            }
            let q = st.terms.intern_qname(nm.clone());
            if let Some(&i) = st.opaque_blocks.names.get(&q) {
                let other = st.opaque_blocks.unfolding[i as usize].clone();
                closed.extend(other);
            } else {
                // `yell nm accum = setCurrentRange (getRange nm) $ do
                //    warning (UnfoldTransparentName nm); pure accum`, printed
                // by `Pretty/Warning.hs:723-724`.  Nothing is added.
                let range = st
                    .side
                    .intern_range(agda_syntax::position::HasRange::range(prenom));
                st.warn(crate::monad::state::TCWarning {
                    deferred: false,
                    terms: crate::monad::state::PrintedTerms::No,
                    name: "UnfoldTransparentName",
                    range,
                    message: format!(
                        "The name {}, mentioned by an unfolding clause, does not belong \
                         to an opaque block. This has no effect.",
                        prenom.name
                    )
                    .into(),
                    context: None,
                });
            }
        }
        let i = st.opaque_blocks.push_block(b.id, closed);
        for q in b.decls.iter() {
            let q = st.terms.intern_qname(q.clone());
            st.opaque_blocks.names.insert(q, i);
        }
    }

    // `addBackcopy` (`Opacity.hs:142`):
    //
    //   names' = foldr addBackcopy names (HashMap.toList backcopies)
    //   addBackcopy (from, prop) map
    //     | Just id <- Map.lookup from map = foldr (flip Map.insert id) map prop
    //     | otherwise = map
    //
    // "Since modules importing this one won't know how to canonicalise names
    // we have defined, we make the work easier for them by associating copies
    // with their original's opaque blocks."  Within one run `canonise` already
    // follows a copy to its original before `names` is consulted, so this adds
    // nothing this run can observe; it is what an *importer* reads, through
    // the interface's opaque names (an importer has no `canonical` entry for a
    // copy made here).  `stNameCopies` maps an original to its copies; here
    // the same pairs are the ones this walk added to `canonical`, the other
    // way round.  Only this module's: an earlier module's copies were
    // associated by its own call, and its originals' blocks were known then.
    if st.opaque_blocks.names.is_empty() {
        return;
    }
    for (new, old) in copies {
        let from = st.terms.intern_qname(old.clone());
        if let Some(&i) = st.opaque_blocks.names.get(&from) {
            let to = st.terms.intern_qname(new.clone());
            st.opaque_blocks.names.insert(to, i);
        }
    }
}

/// The [`RedEnv`] that [`in_concrete_or_abstract_mode`] would enter for the
/// raw definition `def`, starting from `env`: its own concreteness, its own
/// opaque block (or none), and `env`'s current module.
#[must_use]
pub fn red_env_for_def(env: &TCEnv, def: &Definition) -> RedEnv {
    RedEnv {
        abstract_mode: match def_abstract(def) {
            IsAbstract::AbstractDef => AbstractMode::AbstractMode,
            IsAbstract::ConcreteDef => AbstractMode::ConcreteMode,
        },
        current_module: env.cold.current_module,
        current_opaque_id: match def_opaque(def) {
            IsOpaque::OpaqueDef(i) => Some(i),
            IsOpaque::TransparentDef => None,
        },
        mutual_block: env.cold.mutual_block,
        anonymous_modules: env.cold.anonymous_modules,
    }
}

/// `inConcreteOrAbstractMode` (`Monad/Signature.hs:1580`).
///
/// ```haskell
/// inConcreteOrAbstractMode q cont = do
///   def <- ignoreAbstractMode $ getConstInfo q
///   let k1 = case defAbstract def of
///         AbstractDef -> inAbstractMode
///         ConcreteDef -> inConcreteMode
///       k2 = case defOpaque def of
///         OpaqueDef i    -> underOpaqueId i
///         TransparentDef -> notUnderOpaque
///   k2 (k1 (cont def))
/// ```
///
/// Takes the raw definition's two attributes rather than the definition, so
/// that the caller keeps its own borrow of it.
pub fn in_concrete_or_abstract_mode<R>(
    tc: &mut Tc<'_>,
    d: DefId,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let (abs, opq) = match tc.st.definition(d) {
        Some(def) => (def_abstract(def), def_opaque(def)),
        None => (IsAbstract::ConcreteDef, IsOpaque::TransparentDef),
    };
    let oid = match opq {
        IsOpaque::OpaqueDef(i) => Some(i),
        IsOpaque::TransparentDef => None,
    };
    with_opaque_id(tc, oid, |tc| with_is_abstract(tc, abs, k))
}
