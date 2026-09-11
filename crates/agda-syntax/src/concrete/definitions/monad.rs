//! Mirrors `Agda.Syntax.Concrete.Definitions.Monad`: the state the nicifier
//! carries while it runs.
//!
//! # Deviation from the Haskell original
//!
//! Upstream this is
//!
//! ```haskell
//! newtype Nice a = Nice (ReaderT NiceEnv (ExceptT DeclarationException (State NiceState)) a)
//! ```
//!
//! Per the porting conventions there is no monad-transformer tower here.
//! [`Nice`] is a plain struct holding the environment and the state, its
//! operations are `&mut self` methods, and every operation that can fail
//! returns [`NiceResult`].  Concretely:
//!
//! | Haskell                    | here                                        |
//! |----------------------------|---------------------------------------------|
//! | `use loneSigs`             | `nice.state.lone_sigs`                      |
//! | `loneSigs .= x`            | `nice.state.lone_sigs = x`                  |
//! | `throwError`               | `Err(...)` via [`Nice::declaration_exception`] |
//! | `declarationWarning w`     | [`Nice::declaration_warning`]               |
//! | `local (f .) m`            | `with_*` methods taking a closure           |
//! | `runNice env m`            | [`run_nice`]                                |
//!
//! Two behavioural details of the transformer stack are preserved explicitly:
//!
//! * **The state survives an exception.**  `ExceptT` over `State` (rather than
//!   `StateT` over `Except`) means that a thrown `DeclarationException` does not
//!   roll the state back; in particular the warnings collected so far are still
//!   reported.  Here the state simply lives in a `&mut Nice` that the `?`
//!   unwinds past, so this is automatic.
//! * **Warnings are a stack, reversed on the way out.**  `niceWarn` prepends
//!   and `runNice` reverses.  Here the vector is appended to and needs no
//!   reversal; the observable order (chronological) is the same, and the `O(n)`
//!   reversal is gone.
//!
//! [`LoneSigs`] is a `BTreeMap` rather than a `HashMap` because upstream's
//! `Data.Map` is ordered and the nicifier *depends* on the order: `Map.elems`
//! feeds the `MissingDefinitions` warning and `loneFuns` decides which type
//! signature a run of clauses is offered to first.

use crate::common::{
    Arg, Catchall, CoverageCheck, ForceRecordEta, KwRange, NameId, Null, PositivityCheck,
    UniverseCheck,
};
use crate::concrete::definitions::errors::{
    DeclarationException, DeclarationException_, DeclarationWarning, DeclarationWarning_,
};
use crate::concrete::definitions::types::{DataRecOrFun, TerminationCheck};
use crate::concrete::name::{IsNoName, Name};
use crate::concrete::WhereClause_;
use crate::position::Range;
use crate::top_level_module_name::boot::ModuleNameHash;
use agda_utils::List1;
use std::collections::BTreeMap;

/// The result of a fallible nicifier operation.
///
/// Deviation: upstream this is the `MonadError DeclarationException` of the
/// `Nice` monad.
/// Boxed deliberately.  `DeclarationException` is >=648 bytes, so an
/// unboxed `Err` variant makes every `Ok` return from the nicifier move that
/// much -- clippy flags it 73 times across this module.  Errors here are rare
/// and cold; the `Ok` path is the whole nicifier.
pub type NiceResult<T> = Result<T, Box<DeclarationException>>;

/// Nicifier parameters (`NiceEnv`).
#[derive(Clone, Debug, Default)]
pub struct NiceEnv {
    /// We are in a module declared `--safe` which is not a builtin module.
    pub safe_but_not_builtin: bool,
    /// Are we checking a `where` module?
    pub checking_where: WhereClause_,
}

/// A type signature that is waiting for its definition.
#[derive(Clone, Debug)]
pub struct LoneSig {
    pub range: Range,
    /// If this `is_no_name`, this name can have a different [`NameId`] than the
    /// key of [`LoneSigs`] pointing to it.
    pub name: Name,
    pub kind: DataRecOrFun,
}

/// Lone type signatures that wait for their definition.
///
/// We retain the [`Name`] also in the codomain since `Name` as a key is up to
/// `Eq Name`, which ignores the range.  Without ranges, names are not unique in
/// case the user gives a second definition of the same name; that would cause
/// problems in `replace_sigs`, which might replace the wrong signature.
///
/// Another reason is that we want to distinguish different occurrences of
/// `NoName` in a mutual block (issue #4157).  The `NoName` in the codomain will
/// have a unique [`NameId`].
pub type LoneSigs = BTreeMap<Name, LoneSig>;

/// Stack of warnings, in chronological order.
///
/// (Upstream this is a stack whose head is the *last* warning; see the module
/// deviation note.)
pub type NiceWarnings = Vec<DeclarationWarning>;

/// Nicifier state (`NiceState`).
#[derive(Clone, Debug)]
pub struct NiceState {
    /// `_loneSigs`.
    pub lone_sigs: LoneSigs,
    /// `_termChk`: termination checking pragma waiting for a definition.
    pub term_chk: TerminationCheck,
    /// `_posChk`: positivity checking pragma waiting for a definition.
    pub pos_chk: PositivityCheck,
    /// `_uniChk`: universe checking pragma waiting for a data/rec signature or
    /// definition.
    pub uni_chk: UniverseCheck,
    /// `_forceEta`: `ETA_EQUALITY` pragma waiting for a record signature or
    /// definition.
    pub force_eta: ForceRecordEta,
    /// `_catchall`: catchall pragma waiting for a function clause.
    pub catchall: Catchall,
    /// `_covChk`: coverage pragma waiting for a definition.
    pub cov_chk: CoverageCheck,
    /// `niceWarn`.
    pub nice_warn: NiceWarnings,
    /// `_nameId`: we distinguish different `NoName`s (anonymous definitions) by
    /// a unique [`NameId`].
    pub name_id: NameId,
}

impl Default for NiceState {
    /// `initNiceState`.
    fn default() -> Self {
        NiceState {
            lone_sigs: BTreeMap::new(),
            term_chk: TerminationCheck::TerminationCheck,
            pos_chk: PositivityCheck::YesPositivityCheck,
            uni_chk: UniverseCheck::YesUniverseCheck,
            force_eta: ForceRecordEta::NoForceRecordEta,
            catchall: Catchall::NoCatchall,
            cov_chk: CoverageCheck::YesCoverageCheck,
            nice_warn: Vec::new(),
            name_id: NameId(1, ModuleNameHash::NONE),
        }
    }
}

impl NiceState {
    /// `initNiceState`.
    pub fn new() -> NiceState {
        NiceState::default()
    }
}

/// The nicifier "monad": the environment plus the mutable state.
#[derive(Clone, Debug, Default)]
pub struct Nice {
    pub env: NiceEnv,
    pub state: NiceState,
}

/// `runNice env m`: run a nicifier computation, returning its result and the
/// warnings in chronological order.
pub fn run_nice<A>(
    env: NiceEnv,
    f: impl FnOnce(&mut Nice) -> NiceResult<A>,
) -> (NiceResult<A>, NiceWarnings) {
    let mut nice = Nice {
        env,
        state: NiceState::new(),
    };
    let r = f(&mut nice);
    (r, nice.state.nice_warn)
}

impl Nice {
    pub fn new(env: NiceEnv) -> Nice {
        Nice {
            env,
            state: NiceState::new(),
        }
    }

    /* ---------------------------------------------------------------- */
    /* Name identifiers                                                 */
    /* ---------------------------------------------------------------- */

    /// `nextNameId`.
    pub fn next_name_id(&mut self) -> NameId {
        let i = self.state.name_id;
        self.state.name_id = i.succ();
        i
    }

    /* ---------------------------------------------------------------- */
    /* Handling the lone signatures, stored to infer mutual blocks       */
    /* ---------------------------------------------------------------- */

    /// `addLoneSig`: add a lone signature to the state, returning the name
    /// (made unique if it `is_no_name`).
    #[track_caller]
    pub fn add_lone_sig(&mut self, r: Range, x: Name, k: DataRecOrFun) -> NiceResult<Name> {
        // Andreas, 2020-05-19, issue #4157: make `_` unique.
        let x_ = match &x {
            Name::Name { .. } => x.clone(),
            Name::NoName { range, .. } => {
                let range = range.clone();
                Name::NoName {
                    range,
                    id: self.next_name_id(),
                }
            }
        };
        let previous = self.state.lone_sigs.insert(
            x.clone(),
            LoneSig {
                range: r.clone(),
                name: x_.clone(),
                kind: k,
            },
        );
        if let Some(y) = previous {
            return Err(Box::new(self.exception(if !x.is_no_name() {
                DeclarationException_::DuplicateDefinition(x, y.range)
            } else {
                DeclarationException_::DuplicateAnonDeclaration(r, y.range)
            })));
        }
        Ok(x_)
    }

    /// `removeLoneSig`.
    pub fn remove_lone_sig(&mut self, x: &Name) {
        self.state.lone_sigs.remove(x);
    }

    /// `getSig`: search for a forward type signature.
    pub fn get_sig(&self, x: &Name) -> Option<DataRecOrFun> {
        self.state.lone_sigs.get(x).map(|s| s.kind.clone())
    }

    /// `noLoneSigs`.
    pub fn no_lone_sigs(&self) -> bool {
        self.state.lone_sigs.is_empty()
    }

    /// `forgetLoneSigs`.
    pub fn forget_lone_sigs(&mut self) {
        self.state.lone_sigs.clear();
    }

    /// Take the lone signatures out of the state, leaving it empty.
    ///
    /// Deviation: upstream writes `turnLoneSignaturesIntoAxioms ds =<< use
    /// loneSigs`, i.e. reads the map and then clears it inside
    /// `checkLoneSigs`.  Reading and clearing in one move avoids cloning the
    /// map.
    pub fn take_lone_sigs(&mut self) -> LoneSigs {
        std::mem::take(&mut self.state.lone_sigs)
    }

    /// `checkLoneSigs`: ensure that all forward declarations have been given a
    /// definition, warning about those that have not.
    #[track_caller]
    pub fn check_lone_sigs(&mut self, xs: &LoneSigs) {
        self.forget_lone_sigs();
        if let Some(ss) =
            List1::from_iter_checked(xs.values().map(|s| (s.name.clone(), s.range.clone())))
        {
            self.declaration_warning(DeclarationWarning_::MissingDefinitions(ss));
        }
    }

    /// `breakImplicitMutualBlock`: ensure that all forward declarations have
    /// been given a definition, raising an error indicating *why* they would
    /// have had to have been defined.
    #[track_caller]
    pub fn break_implicit_mutual_block(&mut self, r: KwRange, why: &str) -> NiceResult<()> {
        // Andreas, 2023-09-07: we discard the `loneSigRange`s because the
        // `Name` already has a range.
        if let Some(xs) =
            List1::from_iter_checked(self.state.lone_sigs.values().map(|s| s.name.clone()))
        {
            return Err(Box::new(
                self.exception(DeclarationException_::DisallowedInterleavedMutual(
                    r,
                    why.to_owned(),
                    xs,
                )),
            ));
        }
        Ok(())
    }

    /// `loneFuns`: names of lone function signatures, plus their unique names.
    pub fn lone_funs(&self) -> Vec<(Name, Arg<Name>)> {
        lone_funs(&self.state.lone_sigs)
    }

    /* ---------------------------------------------------------------- */
    /* Pragmas waiting for a declaration                                */
    /* ---------------------------------------------------------------- */

    /// `withTerminationCheckPragma`.
    pub fn with_termination_check_pragma<T>(
        &mut self,
        tc: TerminationCheck,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.term_chk, tc);
        let r = f(self);
        self.state.term_chk = old;
        r
    }

    /// `withCoverageCheckPragma`.
    pub fn with_coverage_check_pragma<T>(
        &mut self,
        cc: CoverageCheck,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.cov_chk, cc);
        let r = f(self);
        self.state.cov_chk = old;
        r
    }

    /// `withEtaEqualityPragma`.
    pub fn with_eta_equality_pragma<T>(
        &mut self,
        eta: ForceRecordEta,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.force_eta, eta);
        let r = f(self);
        self.state.force_eta = old;
        r
    }

    /// `withPositivityCheckPragma`.
    pub fn with_positivity_check_pragma<T>(
        &mut self,
        pc: PositivityCheck,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.pos_chk, pc);
        let r = f(self);
        self.state.pos_chk = old;
        r
    }

    /// `withUniverseCheckPragma`.
    pub fn with_universe_check_pragma<T>(
        &mut self,
        uc: UniverseCheck,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.uni_chk, uc);
        let r = f(self);
        self.state.uni_chk = old;
        r
    }

    /// `withCatchallPragma`.
    pub fn with_catchall_pragma<T>(
        &mut self,
        ca: Catchall,
        f: impl FnOnce(&mut Nice) -> NiceResult<T>,
    ) -> NiceResult<T> {
        let old = std::mem::replace(&mut self.state.catchall, ca);
        let r = f(self);
        self.state.catchall = old;
        r
    }

    /// `popCatchallPragma`: get the current catchall pragma, and reset it for
    /// the next clause.
    pub fn pop_catchall_pragma(&mut self) -> Catchall {
        std::mem::replace(&mut self.state.catchall, Catchall::empty())
    }

    /* ---------------------------------------------------------------- */
    /* Errors and warnings                                              */
    /* ---------------------------------------------------------------- */

    /// `niceWarning`: add a new warning.
    pub fn nice_warning(&mut self, w: DeclarationWarning) {
        self.state.nice_warn.push(w);
    }

    /// `declarationException`, without the throw: build the exception,
    /// recording the caller's location.
    #[track_caller]
    pub fn exception(&self, e: DeclarationException_) -> DeclarationException {
        DeclarationException::new(e)
    }

    /// `declarationException`.
    #[track_caller]
    pub fn declaration_exception<T>(&self, e: DeclarationException_) -> NiceResult<T> {
        Err(Box::new(DeclarationException::new(e)))
    }

    /// `declarationWarning`.
    #[track_caller]
    pub fn declaration_warning(&mut self, w: DeclarationWarning_) {
        self.nice_warning(DeclarationWarning::new(w));
    }
}

/// `loneFuns`.
pub fn lone_funs(ls: &LoneSigs) -> Vec<(Name, Arg<Name>)> {
    ls.iter()
        .filter_map(|(x, s)| match &s.kind {
            DataRecOrFun::FunName(ai, _, _) => {
                Some((x.clone(), Arg::new(ai.clone(), s.name.clone())))
            }
            _ => None,
        })
        .collect()
}

/// `loneSigsFromLoneNames`: create a [`LoneSigs`] map from an association list.
pub fn lone_sigs_from_lone_names(
    xs: impl IntoIterator<Item = (Range, Name, DataRecOrFun)>,
) -> LoneSigs {
    let mut m = LoneSigs::new();
    for (r, x, k) in xs {
        // Upstream `Map.fromListWith __IMPOSSIBLE__`: the names are distinct by
        // construction.
        let previous = m.insert(
            x.clone(),
            LoneSig {
                range: r,
                name: x,
                kind: k,
            },
        );
        debug_assert!(previous.is_none(), "loneSigsFromLoneNames: duplicate name");
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::default_arg_info;
    use crate::concrete::name::simple_name;

    fn fun_kind() -> DataRecOrFun {
        DataRecOrFun::FunName(
            default_arg_info(),
            TerminationCheck::TerminationCheck,
            CoverageCheck::YesCoverageCheck,
        )
    }

    fn data_kind() -> DataRecOrFun {
        DataRecOrFun::DataName {
            pos_check: PositivityCheck::YesPositivityCheck,
            uni_check: UniverseCheck::YesUniverseCheck,
        }
    }

    #[test]
    fn adding_and_removing_lone_signatures() {
        let mut n = Nice::default();
        assert!(n.no_lone_sigs());
        n.add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap();
        assert!(!n.no_lone_sigs());
        assert!(n.get_sig(&simple_name("f")).unwrap().is_fun_name());
        n.remove_lone_sig(&simple_name("f"));
        assert!(n.no_lone_sigs());
    }

    #[test]
    fn a_second_signature_for_the_same_name_is_a_duplicate_definition() {
        let mut n = Nice::default();
        n.add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap();
        let e = n
            .add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap_err();
        assert_eq!(e.exception.name(), "DuplicateDefinition");
    }

    #[test]
    fn anonymous_signatures_get_distinct_identifiers() {
        let mut n = Nice::default();
        let a = n
            .add_lone_sig(Range::None, Name::no_name(Range::None), fun_kind())
            .unwrap();
        // The key is the original `NoName`, so a second one collides; that is
        // upstream's `DuplicateAnonDeclaration`.
        let e = n
            .add_lone_sig(Range::None, Name::no_name(Range::None), fun_kind())
            .unwrap_err();
        assert_eq!(e.exception.name(), "DuplicateAnonDeclaration");
        match a {
            Name::NoName { id, .. } => assert_eq!(id.from_enum(), 1),
            _ => panic!("expected a NoName"),
        }
    }

    #[test]
    fn unfinished_signatures_warn_and_are_cleared() {
        let mut n = Nice::default();
        n.add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap();
        let ls = n.take_lone_sigs();
        n.check_lone_sigs(&ls);
        assert!(n.no_lone_sigs());
        assert_eq!(n.state.nice_warn.len(), 1);
        assert_eq!(n.state.nice_warn[0].name(), "MissingDefinitions");
    }

    #[test]
    fn breaking_an_implicit_mutual_block_reports_the_lone_names() {
        let mut n = Nice::default();
        assert!(n
            .break_implicit_mutual_block(KwRange::empty(), "`mutual` blocks")
            .is_ok());
        n.add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap();
        let e = n
            .break_implicit_mutual_block(KwRange::empty(), "`mutual` blocks")
            .unwrap_err();
        assert_eq!(e.exception.name(), "DisallowedInterleavedMutual");
    }

    #[test]
    fn lone_funs_only_lists_function_signatures() {
        let mut n = Nice::default();
        n.add_lone_sig(Range::None, simple_name("f"), fun_kind())
            .unwrap();
        n.add_lone_sig(Range::None, simple_name("D"), data_kind())
            .unwrap();
        let fs = n.lone_funs();
        assert_eq!(fs.len(), 1);
        assert_eq!(fs[0].0, simple_name("f"));
    }

    #[test]
    fn pragma_scoping_restores_the_previous_value() {
        let mut n = Nice::default();
        n.with_positivity_check_pragma(PositivityCheck::NoPositivityCheck, |n| {
            assert_eq!(n.state.pos_chk, PositivityCheck::NoPositivityCheck);
            Ok(())
        })
        .unwrap();
        assert_eq!(n.state.pos_chk, PositivityCheck::YesPositivityCheck);
    }

    #[test]
    fn popping_the_catchall_pragma_clears_it() {
        let mut n = Nice::default();
        n.state.catchall = Catchall::YesCatchall(Range::None);
        assert!(matches!(n.pop_catchall_pragma(), Catchall::YesCatchall(_)));
        assert!(matches!(n.state.catchall, Catchall::NoCatchall));
    }

    #[test]
    fn warnings_come_out_in_chronological_order() {
        let (r, ws) = run_nice(NiceEnv::default(), |n| {
            n.declaration_warning(DeclarationWarning_::EmptyMutual(KwRange::empty()));
            n.declaration_warning(DeclarationWarning_::EmptyPrivate(KwRange::empty()));
            Ok(())
        });
        assert!(r.is_ok());
        assert_eq!(ws.len(), 2);
        assert_eq!(ws[0].name(), "EmptyMutual");
        assert_eq!(ws[1].name(), "EmptyPrivate");
    }
}
