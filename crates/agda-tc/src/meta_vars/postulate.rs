//! `openMetasToPostulates` (`TypeChecking/MetaVars.hs:1958-1990`).
//!
//! ```haskell
//! -- Andreas, 2016-08-03, issue #964
//! -- When open metas are allowed,
//! -- permanently freeze them now by turning them into postulates.
//! -- This will enable serialization.
//! unless (includeStateChanges isMain) $
//!   whenM (optAllowUnsolved <$> pragmaOptions) $ do
//!     withCurrentModule (scope ^. scopeCurrent) openMetasToPostulates
//!     -- Clear constraints as they might refer to what
//!     -- they think are open metas.
//!     stAwakeConstraints    `setTCLens` []
//!     stSleepingConstraints `setTCLens` []
//! ```
//!
//! (`Interaction/Imports.hs:1521-1534`.)  An *imported* module checked under
//! its own `--allow-unsolved-metas` ends with each open meta `_n` solved by a
//! fresh postulate `unsolved#meta.n` of the meta's type, so its interface
//! mentions no metavariable and an importer sees a constant.
//!
//! Without it such a module's image held a metavariable and was a warm answer
//! only, never importable, and so was every module above it: 1lab's
//! `1Lab.Reflection.Regularity` (one hole, under the flag) is imported by
//! `1Lab.Prelude`, and 629 of 728 modules were re-checked from source by each
//! of their importers.
//!
//! # What is narrower than upstream
//!
//! * Upstream clears the leftover constraints.  This port refuses a run whose
//!   `--allow-unsolved-metas` module left a *constraint* (the audit forgives
//!   the metas row only), so nothing is cleared: with a constraint still on
//!   a queue nothing is turned ([`Outcome::Constraints`]), and the module
//!   stays as it was, not importable.
//! * Only a plain `OpenMeta` is turned.  A meta that is open as a
//!   `BlockedConst` or a `PostponedTypeCheckingProblem`, or whose type ends in
//!   a `Dummy` (upstream's `dummyTypeToOmega`, issue #3730), turns nothing
//!   ([`Outcome::Unsupported`]).
//!
//! Both are the over-rejecting direction: the module is then exactly what it
//! was before this was ported.

use crate::monad::base::{MetaInstantiation, Tc, TCM};
use crate::monad::state::{Definition, Defn, Instantiation, Language};
use crate::syntax_internal::{Blocker, Term, Tier};
use agda_syntax::abstract_syntax::name::{ModuleName, Name, QName};
use agda_syntax::common::MetaId;
use agda_syntax::top_level_module_name::ModuleNameHash;

/// What [`open_metas_to_postulates`] did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// Every open meta of the range is now a postulate; the count.
    Turned(usize),
    /// A constraint is still awake or asleep: nothing was turned.
    Constraints,
    /// An open meta of a shape this port does not turn: nothing was turned.
    Unsupported,
}

/// `openMetasToPostulates` for the metas `metas` of the module `module`, the
/// ones an imported module opened (upstream's `stOpenMetaStore` of that
/// module's own `TCState`).
pub fn open_metas_to_postulates(
    tc: &mut Tc<'_>,
    module: &ModuleName,
    metas: std::ops::Range<usize>,
) -> TCM<Outcome> {
    let open: Vec<MetaId> = metas
        .map(|i| MetaId::new(i as u64, ModuleNameHash::NONE))
        .filter(|m| tc.st.meta(*m).instantiation.is_open())
        .collect();
    if open.is_empty() {
        return Ok(Outcome::Turned(0));
    }
    if tc.st.awake_constraint_count() != 0 || tc.st.live_constraints().next().is_some() {
        return Ok(Outcome::Constraints);
    }
    // Decide for all of them before turning any.
    let mut types = Vec::with_capacity(open.len());
    for &x in &open {
        if !matches!(tc.st.meta(x).instantiation, MetaInstantiation::OpenMeta(_)) {
            return Ok(Outcome::Unsupported);
        }
        // `jMetaType $ mvJudgement mv`, the type over the meta's whole context.
        let tt = crate::meta_vars::meta_teletype(tc, x);
        tc.st.terms.force_deep(tt.ty.term);
        if matches!(tc.st.terms.view(tt.ty.term), Term::Dummy(..)) {
            return Ok(Outcome::Unsupported);
        }
        let t = tt.force(&mut tc.st.terms, Tier::Scratch);
        types.push(tc.st.terms.promote_ty(t));
    }
    for (&x, ty) in open.iter().zip(types) {
        // `s = "unsolved#meta." ++ filter (/= '_') (render (prettyTCM x))`,
        // `n <- freshName r s`, `q = A.QName m n`.
        let s = format!("unsolved#meta.{}", x.id);
        let proto = Name::make(
            agda_syntax::common::NameId::new(0, ModuleNameHash::NONE),
            agda_syntax::concrete::name::simple_name(&s),
            agda_syntax::position::Range::None,
            Default::default(),
            false,
        );
        let n = tc.st.fresh_name_like(&proto);
        let q = tc.st.terms.intern_qname(QName::new(module.clone(), n));
        // `addConstant' q defaultArgInfo t defaultAxiom`.
        let mutual = tc.st.new_mutual_block();
        tc.st.add_definition(Definition {
            name: q,
            ty,
            modality: agda_syntax::common::Modality::default(),
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual,
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: Default::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            blocked: Blocker::never(),
            language: Language::WithoutK,
            the_def: Defn::Axiom { constr_transp: false },
        });
        // `updateMetaVar x $ \ mv0 -> mv0 { mvInstantiation = InstV $
        // Instantiation { instTel = [], instBody = Def q [] } }`: written
        // straight into the store, frozen or not, and nothing is woken (there
        // is no constraint to wake).
        let body = tc.st.terms.def(Tier::Scratch, q, &[]);
        let body = tc.st.terms.promote(body);
        let id = tc.st.push_instantiation(Instantiation { tel: Box::new([]), body });
        tc.st.set_instantiation(x, MetaInstantiation::InstV(id));
    }
    Ok(Outcome::Turned(open.len()))
}

