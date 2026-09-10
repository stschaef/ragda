//! Mirrors `Agda.Syntax.Concrete.Definitions`: preprocess concrete
//! [`Declaration`]s, producing [`NiceDeclaration`]s.
//!
//! * Attach fixity and syntax declarations to the definition they refer to.
//! * Distribute the following attributes to the individual definitions:
//!   `abstract`, `instance`, `postulate`, `primitive`, `private`, termination
//!   pragmas.
//! * Gather the function clauses belonging to one function definition.
//! * Expand ellipsis `...` in function clauses following `with`.
//! * Infer mutual blocks.  A block starts when a lone signature is encountered,
//!   and ends when all lone signatures have seen their definition.
//! * Handle interleaved mutual blocks.  In an `interleaved mutual` block we
//!   leave the data and fun sigs in place; classify signatures in a
//!   `constructor` block based on their return type and group them all as a
//!   data def at the position in the block where the first constructor for the
//!   data sig in question occurred; classify fun clauses based on the declared
//!   function used and group them all as a fundef at the position in the block
//!   where the first such fun clause appeared.
//! * Report basic well-formedness errors when one of the above transformations
//!   fails.  When possible, errors should be deferred to the scope checking
//!   phase (`ConcreteToAbstract`), where we are in the TCM and can produce more
//!   informative error messages.
//!
//! # Deviation from the Haskell original
//!
//! * The `Nice` monad is an explicit struct; see [`monad`].
//! * `niceDeclarations` is a huge `where`-block closing over the `Fixities`
//!   argument.  Here that is [`Nicifier`], a borrow of the state plus the
//!   fixities, whose methods are the `where`-bound functions.  Nothing is
//!   public that upstream does not export.
//! * `nice1 :: [Declaration] -> Nice ([NiceDeclaration], [Declaration])`
//!   consumes a prefix of its input and hands back the tail.  Here the input is
//!   a `VecDeque<Declaration>` taken by `&mut`, and the function pops what it
//!   consumed: same behaviour, `O(1)` instead of rebuilding the list spine, and
//!   no risk of accidentally returning the wrong tail.
//! * The `Updater`/`ChangeT` monad of `Agda.Utils.Update` (used only to know
//!   whether `mkAbstract` and friends did anything, so that `UselessAbstract`
//!   can be reported) becomes a `bool` return value with in-place mutation.
//!   The block functions clone the declarations first, because upstream keeps
//!   the *unmodified* list when nothing was marked dirty and persistent data
//!   structures make that free.
//! * The `MakeAbstract` / `MakePrivate` / `MakeMacro` type classes have exactly
//!   the instances used here, so they are ordinary methods rather than traits.

pub mod errors;
pub mod monad;
pub mod types;

pub use errors::{
    DeclarationException, DeclarationException_, DeclarationWarning, DeclarationWarning_,
    OpenOrImport, unsafe_pragma,
};
pub use monad::{Nice, NiceEnv, NiceResult, NiceWarnings, run_nice};
pub use types::{
    Clause, DataRecOrFun, InMutual, KindOfBlock, Measure, NiceConstructor, NiceDeclaration,
    NiceTypeSignature, TerminationCheck, decl_name,
};

use crate::common::{
    Access, Arg, ArgInfo, Catchall, CoverageCheck, DataOrRecord, DataOrRecordBare, Erased,
    ForceRecordEta, Hiding, IsAbstract, IsInstance, IsMacro, KwRange, LensHiding, LensQuantity,
    LensRewriteAnn, Null, Origin, PositivityCheck, RewriteAnn, UniverseCheck, default_arg_info,
    default_erased, is_rewrite, kw_range, same_modality, visible,
};
use crate::concrete::definitions::monad::{LoneSigs, lone_sigs_from_lone_names};
use crate::concrete::definitions::types::{
    Axiom, DeclNum, FunDef, FunSig, InferredMutual, InterleavedDecl, InterleavedState,
    MutualChecks, NiceDataDef, NiceDataSig, NiceField, NiceFunClause, NiceGeneralize, NiceImport,
    NiceModule, NiceModuleMacro, NiceMutual, NiceOpaque, NiceOpen, NicePatternSyn, NiceRecDef,
    NiceRecSig, NiceUnquoteData, NiceUnquoteDecl, NiceUnquoteDef, PrimitiveFunction,
};
use crate::concrete::name::{IsNoName, Name, QName};
use crate::concrete::pattern::{
    EllipsisHole, ellipsis_hole, fill_ellipsis, has_ellipsis, is_ellipsis,
    number_of_with_patterns, pattern_qnames,
};
use crate::concrete::{
    Declaration, DefParameters, Expr, ImportAs, LHS, Parameters, Pattern, Pragma, RHS,
    RecordDirective, TacticAttribute, WhereClause, def_parameters_to_parameters,
    expr_to_pattern_with_holes, is_single_identifier_p, parameters_to_def_parameters,
    parameters_to_telescope, return_expr,
};
use crate::fixity::Fixity_;
use crate::notation::string_parts;
use crate::position::{HasRange, KillRange, Range, SetRange, fuse_ranges};
use agda_utils::List1;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// `Agda.Syntax.Concrete.Fixity.Fixities`.
///
/// Ownership note: `Agda.Syntax.Concrete.Fixity` has not been ported yet, and
/// it is a module the nicifier only *consumes*.  The alias is spelled out here
/// so that this module compiles on its own; it must become a re-export of
/// `crate::concrete::fixity::Fixities` when that module lands.
pub type Fixities = BTreeMap<Name, Fixity_>;

/* ========================================================================== */
/* Combining the checks of a mutual block                                     */
/* ========================================================================== */

/// Check that declarations in a mutual block are consistently equipped with
/// `MEASURE` pragmas, or whether there is a `NO_TERMINATION_CHECK` pragma.
pub fn combine_termination_checks(
    r: &Range,
    tcs: Vec<TerminationCheck>,
) -> NiceResult<TerminationCheck> {
    // Upstream `loop` is a right fold with `TerminationCheck` as the unit.
    let mut acc = TerminationCheck::TerminationCheck;
    for tc in tcs.into_iter().rev() {
        acc = combine2_termination_checks(r, tc, acc)?;
    }
    Ok(acc)
}

fn combine2_termination_checks(
    r: &Range,
    tc: TerminationCheck,
    tc2: TerminationCheck,
) -> NiceResult<TerminationCheck> {
    use TerminationCheck::*;
    let failure = |r: &Range| -> NiceResult<TerminationCheck> {
        Err(DeclarationException::new(
            DeclarationException_::InvalidMeasureMutual(r.clone()),
        ))
    };
    Ok(match (tc, tc2) {
        (TerminationCheck, tc2) => tc2,
        (tc, TerminationCheck) => tc,
        (NonTerminating, NonTerminating) => NonTerminating,
        (NoTerminationCheck, NoTerminationCheck) => NoTerminationCheck,
        (NoTerminationCheck, Terminating) => Terminating,
        (Terminating, NoTerminationCheck) => Terminating,
        (Terminating, Terminating) => Terminating,
        (tc @ TerminationMeasure(..), TerminationMeasure(..)) => tc,
        (TerminationMeasure(r, _), NoTerminationCheck) => return failure(&r),
        (TerminationMeasure(r, _), Terminating) => return failure(&r),
        (NoTerminationCheck, TerminationMeasure(r, _)) => return failure(&r),
        (Terminating, TerminationMeasure(r, _)) => return failure(&r),
        (TerminationMeasure(r, _), NonTerminating) => return failure(&r),
        (NonTerminating, TerminationMeasure(r, _)) => return failure(&r),
        // The remaining four use the range of the whole mutual block.
        (NoTerminationCheck, NonTerminating) => return failure(r),
        (Terminating, NonTerminating) => return failure(r),
        (NonTerminating, NoTerminationCheck) => return failure(r),
        (NonTerminating, Terminating) => return failure(r),
    })
}

/// `combineCoverageChecks`.
pub fn combine_coverage_checks(ccs: impl IntoIterator<Item = CoverageCheck>) -> CoverageCheck {
    ccs.into_iter()
        .fold(CoverageCheck::YesCoverageCheck, CoverageCheck::append)
}

/// `combinePositivityChecks`.
pub fn combine_positivity_checks(
    pcs: impl IntoIterator<Item = PositivityCheck>,
) -> PositivityCheck {
    pcs.into_iter()
        .fold(PositivityCheck::YesPositivityCheck, PositivityCheck::append)
}

/* ========================================================================== */
/* Declaration kinds                                                          */
/* ========================================================================== */

/// Is a nice declaration a lone signature, a definition of names, or neither?
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclKind {
    LoneSigDecl(Range, DataRecOrFun, Name),
    LoneDefs(DataRecOrFun, Vec<Name>),
    OtherDecl,
}

/// `declKind`.
pub fn decl_kind(d: &NiceDeclaration) -> DeclKind {
    use NiceDeclaration as N;
    match d {
        N::FunSig(r, b) => DeclKind::LoneSigDecl(
            r.clone(),
            DataRecOrFun::FunName(b.info.clone(), b.term_check.clone(), b.cov_check),
            b.name.clone(),
        ),
        N::NiceRecSig(r, b) => DeclKind::LoneSigDecl(
            r.clone(),
            DataRecOrFun::RecName {
                pos_check: b.pos_check,
                uni_check: b.uni_check,
                force_eta: b.force_eta,
            },
            b.name.clone(),
        ),
        N::NiceDataSig(r, b) => DeclKind::LoneSigDecl(
            r.clone(),
            DataRecOrFun::DataName {
                pos_check: b.pos_check,
                uni_check: b.uni_check,
            },
            b.name.clone(),
        ),
        N::FunDef(_, b) => DeclKind::LoneDefs(
            DataRecOrFun::FunName(
                b.clauses.head().info.clone(),
                b.term_check.clone(),
                b.cov_check,
            ),
            vec![b.name.clone()],
        ),
        N::NiceDataDef(_, b) => DeclKind::LoneDefs(
            DataRecOrFun::DataName {
                pos_check: b.pos_check,
                uni_check: b.uni_check,
            },
            vec![b.name.clone()],
        ),
        N::NiceUnquoteData(_, b) => DeclKind::LoneDefs(
            DataRecOrFun::DataName {
                pos_check: b.pos_check,
                uni_check: b.uni_check,
            },
            vec![b.name.clone()],
        ),
        N::NiceRecDef(_, b) => DeclKind::LoneDefs(
            DataRecOrFun::RecName {
                pos_check: b.pos_check,
                uni_check: b.uni_check,
                force_eta: b.force_eta,
            },
            vec![b.name.clone()],
        ),
        N::NiceUnquoteDef(_, b) => DeclKind::LoneDefs(
            DataRecOrFun::FunName(
                ArgInfo::default(),
                b.term_check.clone(),
                b.cov_check,
            ),
            b.names.clone(),
        ),
        N::Axiom(..)
        | N::NiceField(..)
        | N::PrimitiveFunction(..)
        | N::NiceMutual(..)
        | N::NiceModule(..)
        | N::NiceModuleMacro(..)
        | N::NiceOpen(..)
        | N::NiceImport(..)
        | N::NicePragma(..)
        | N::NiceFunClause(..)
        | N::NicePatternSyn(..)
        | N::NiceGeneralize(..)
        | N::NiceUnquoteDecl(..)
        | N::NiceLoneConstructor(..)
        | N::NiceOpaque(..) => DeclKind::OtherDecl,
    }
}

/* ========================================================================== */
/* Turning lone signatures into axioms                                        */
/* ========================================================================== */

impl Nice {
    /// Ensure that every signature got its definition.
    ///
    /// Signatures (`FunSig`, `NiceDataSig`, `NiceRecSig`) that are *lone*, i.e.
    /// did not get a definition, are replaced by `Axiom`s so that the scope
    /// checker will not look for accompanying definitions.  Also throws a
    /// `MissingDefinitions` warning for the lone names.
    ///
    /// The length and the ordering of the declaration list are not affected.
    #[track_caller]
    pub fn turn_lone_signatures_into_axioms(
        &mut self,
        ds: Vec<NiceDeclaration>,
        ps: LoneSigs,
    ) -> Vec<NiceDeclaration> {
        // Clear the lone sigs in the state, throw a warning for `ps`.
        self.check_lone_sigs(&ps);
        // Replace in `ds` as indicated by `ps`.
        replace_sigs(ps, ds)
    }
}

/// Replace `(Data/Rec/Fun)Sig`s with `Axiom`s for postulated names.
///
/// In the output, everything should be defined.
pub fn replace_sigs(mut ps: LoneSigs, ds: Vec<NiceDeclaration>) -> Vec<NiceDeclaration> {
    if ps.is_empty() {
        return ds;
    }
    ds.into_iter()
        .map(|d| {
            if ps.is_empty() {
                return d;
            }
            let Some(x) = replaceable_key(&d) else {
                return d;
            };
            // Use the range as a UID to ensure we do not replace the wrong
            // signature.  This could happen if the user wrote a duplicate
            // definition.
            match ps.get(&x) {
                Some(y) if x.range() == y.name.range() => {
                    ps.remove(&x);
                    to_axiom(d)
                }
                _ => d,
            }
        })
        .collect()
}

/// The key under which a *replaceable* declaration — a signature that we can
/// make an `Axiom` out of — is looked up in the lone signatures.
fn replaceable_key(d: &NiceDeclaration) -> Option<Name> {
    use NiceDeclaration as N;
    match d {
        N::FunSig(_, b) => Some(
            // Issue #4881: don't use the unique `NameId` for `NoName` lookups.
            if b.name.is_no_name() {
                Name::no_name(b.name.range())
            } else {
                b.name.clone()
            },
        ),
        N::NiceRecSig(_, b) => Some(b.name.clone()),
        N::NiceDataSig(_, b) => Some(b.name.clone()),
        _ => None,
    }
}

/// Turn a replaceable declaration into the `Axiom` that stands for it.
fn to_axiom(d: NiceDeclaration) -> NiceDeclaration {
    use NiceDeclaration as N;
    match d {
        N::FunSig(r, b) => {
            let mut ai = b.info;
            ai.origin = Origin::Inserted;
            N::Axiom(
                r,
                Box::new(Axiom {
                    access: b.access,
                    is_abstract: b.is_abstract,
                    instance: b.instance,
                    info: ai,
                    name: b.name,
                    ty: b.ty,
                }),
            )
        }
        N::NiceRecSig(r, b) => ret_ax(r, b.erased, b.access, b.is_abstract, b.name, b.params, b.ty),
        N::NiceDataSig(r, b) => {
            ret_ax(r, b.erased, b.access, b.is_abstract, b.name, b.params, b.ty)
        }
        d => d,
    }
}

fn ret_ax(
    r: Range,
    erased: Erased,
    access: Access,
    is_abstract: IsAbstract,
    x: Name,
    pars: Parameters,
    t: Expr,
) -> NiceDeclaration {
    let e = Expr::Generalized(Box::new(Expr::make_pi(
        parameters_to_telescope(r.clone(), pars),
        t,
    )));
    let mut ai = default_arg_info();
    ai.set_quantity(erased.as_quantity());
    ai.origin = Origin::Inserted;
    NiceDeclaration::Axiom(
        r,
        Box::new(Axiom {
            access,
            is_abstract,
            instance: IsInstance::NotInstanceDef,
            info: ai,
            name: x,
            ty: e,
        }),
    )
}

/* ========================================================================== */
/* The nicifier proper                                                        */
/* ========================================================================== */

impl Nice {
    /// `niceDeclarations`.
    ///
    /// Fixities (or, more precisely, syntax declarations) are needed when
    /// grouping function clauses.
    pub fn nice_declarations(
        &mut self,
        fixs: &Fixities,
        ds: Vec<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        // Run the nicifier in an initial environment.  But keep the warnings.
        let saved = std::mem::replace(&mut self.state, monad::NiceState::new());
        self.state.nice_warn = saved.nice_warn.clone();

        let result = (|| -> NiceResult<Vec<NiceDeclaration>> {
            let nds = {
                let mut nicifier = Nicifier { n: self, fixs };
                let mut ds: VecDeque<Declaration> = ds.into();
                nicifier.nice(&mut ds)?
            };

            // Check that every signature got its definition.  We postulate the
            // missing ones and insert them as `Axiom`s in place of the
            // corresponding `FunSig`, `NiceDataSig` or `NiceRecSig`.  This
            // ensures that their names will be in scope but the scope checker
            // will not search for a corresponding definition.  We also throw a
            // `MissingDefinitions` warning.
            let ps = self.take_lone_sigs();
            let ds = self.turn_lone_signatures_into_axioms(nds, ps);

            // Note that `lone_sigs` is now empty.  (Important, since
            // `infer_mutual_blocks` also uses the `lone_sigs` state.)
            let mut nicifier = Nicifier { n: self, fixs };
            nicifier.infer_mutual_blocks(ds)
        })();

        // Restore the old state, but keep the warnings.
        let warns = std::mem::take(&mut self.state.nice_warn);
        self.state = saved;
        self.state.nice_warn = warns;
        result
    }
}

/// The body of `niceDeclarations`: the nicifier state together with the
/// fixities that its `where`-bound helpers close over.
struct Nicifier<'a> {
    n: &'a mut Nice,
    fixs: &'a Fixities,
}

impl Nicifier<'_> {
    /* ---------------------------------------------------------------- */
    /* Mutual block inference                                            */
    /* ---------------------------------------------------------------- */

    /// `inferMutualBlocks`.
    fn infer_mutual_blocks(
        &mut self,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut out = Vec::new();
        let mut ds: VecDeque<NiceDeclaration> = ds.into();
        while let Some(d) = ds.pop_front() {
            match decl_kind(&d) {
                DeclKind::OtherDecl => out.push(d),
                // Andreas, 2017-10-09, issue #2576: report error in
                // ConcreteToAbstract.
                DeclKind::LoneDefs(..) => out.push(d),
                DeclKind::LoneSigDecl(r, k, x) => {
                    self.n.add_lone_sig(r, x, k.clone())?;
                    let rest = std::mem::take(&mut ds).into();
                    let InferredMutual {
                        checks,
                        block: nds0,
                        leftovers: ds1,
                    } = self.until_all_defined(k.mutual_checks(), rest)?;

                    let r_d = d.range();
                    // NB: don't forget the `LoneSig` that the block started
                    // with!
                    let mut block = vec![d];
                    block.extend(nds0);
                    // If we still have lone signatures without any accompanying
                    // definition, we postulate the definition and substitute the
                    // axiom for the lone signature.
                    let ps = self.n.take_lone_sigs();
                    let ds0 = self.n.turn_lone_signatures_into_axioms(block, ps);
                    let ds0 = List1::from_vec(ds0).expect("inferMutualBlocks: empty mutual block");

                    let tc = combine_termination_checks(&r_d, checks.termination)?;
                    let cc = combine_coverage_checks(checks.coverage);
                    let pc = combine_positivity_checks(checks.positivity);
                    out.push(NiceDeclaration::NiceMutual(
                        KwRange::empty(),
                        Box::new(NiceMutual {
                            term_check: tc,
                            cov_check: cc,
                            pos_check: pc,
                            decls: ds0,
                        }),
                    ));
                    ds = ds1.into();
                }
            }
        }
        Ok(out)
    }

    /// `untilAllDefined`.
    fn until_all_defined(
        &mut self,
        mut checks: MutualChecks,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<InferredMutual> {
        let mut block = Vec::new();
        let mut ds: VecDeque<NiceDeclaration> = ds.into();
        loop {
            if self.n.no_lone_sigs() {
                break;
            }
            let Some(d) = ds.pop_front() else { break };
            match decl_kind(&d) {
                DeclKind::LoneSigDecl(r, k, x) => {
                    self.n.add_lone_sig(r, x, k.clone())?;
                    checks = k.mutual_checks().appended(checks);
                }
                DeclKind::LoneDefs(k, xs) => {
                    for x in &xs {
                        self.n.remove_lone_sig(x);
                    }
                    checks = k.mutual_checks().appended(checks);
                }
                DeclKind::OtherDecl => {}
            }
            block.push(d);
        }
        Ok(InferredMutual {
            checks,
            block,
            leftovers: ds.into(),
        })
    }

    /* ---------------------------------------------------------------- */
    /* nice / nice1                                                      */
    /* ---------------------------------------------------------------- */

    /// `nice`.
    fn nice(&mut self, ds: &mut VecDeque<Declaration>) -> NiceResult<Vec<NiceDeclaration>> {
        let mut out = Vec::new();
        while !ds.is_empty() {
            out.extend(self.nice1(ds)?);
        }
        Ok(out)
    }

    /// `nice1`: consume a prefix of `ds` (at least one declaration, unless
    /// `ds` is empty) and return the nice declarations it produced.
    fn nice1(&mut self, ds: &mut VecDeque<Declaration>) -> NiceResult<Vec<NiceDeclaration>> {
        // Andreas, 2017-09-16, issue #2759: no longer `__IMPOSSIBLE__`.
        let Some(d) = ds.pop_front() else {
            return Ok(Vec::new());
        };
        self.nice1_decl(d, ds)
    }

    fn nice1_decl(
        &mut self,
        d: Declaration,
        ds: &mut VecDeque<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        use Declaration as D;
        match d {
            D::TypeSig(b) => {
                let b = *b;
                self.drop_tactic(&b.tactic);
                let info = self.drop_rew(b.info);
                let term_check = self.n.state.term_chk.clone();
                let cov_check = self.n.state.cov_chk;
                // Andreas, 2020-09-28, issue #4950: take only the range of the
                // identifier, since the parser expands type signatures with
                // several identifiers (like `x y z : A`) into several type
                // signatures (with imprecise ranges).
                let r = b.name.range();
                // Register `x` as a lone type signature, to recognize clauses
                // later.
                let x = self.n.add_lone_sig(
                    r.clone(),
                    b.name,
                    DataRecOrFun::FunName(info.clone(), term_check.clone(), cov_check),
                )?;
                Ok(vec![NiceDeclaration::FunSig(
                    r,
                    Box::new(FunSig {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        instance: IsInstance::NotInstanceDef,
                        macro_: IsMacro::NotMacroDef,
                        info,
                        term_check,
                        cov_check,
                        name: x,
                        ty: b.ty,
                    }),
                )])
            }

            // Should not show up: all `FieldSig`s are part of a `Field` block.
            D::FieldSig(_) => unreachable!("FieldSig outside a field block"),

            D::Generalize(r, sigs) if sigs.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyGeneralize(r), ds)
            }
            D::Generalize(_, sigs) => {
                let mut gs = Vec::new();
                for sig in sigs.into_vec() {
                    let r = sig.range();
                    let D::TypeSig(b) = sig else {
                        unreachable!("non-signature in a variable block")
                    };
                    let b = *b;
                    // Andreas, 2022-03-25, issue #5850: warn about
                    // `variable {x} : A`, which is equivalent to
                    // `variable x : A`.
                    if b.info.get_hiding() == Hiding::Hidden {
                        self.n
                            .declaration_warning(DeclarationWarning_::HiddenGeneralize(
                                b.name.range(),
                            ));
                    }
                    // Generalised variables cannot be local rewrite rules.
                    let info = self.drop_rew(b.info);
                    gs.push(NiceDeclaration::NiceGeneralize(
                        r,
                        Box::new(NiceGeneralize {
                            access: Access::PublicAccess,
                            info,
                            tactic: b.tactic,
                            name: b.name,
                            ty: b.ty,
                        }),
                    ));
                }
                Ok(gs)
            }

            d @ D::FunClause(_) => self.nice_fun_clause(d, ds),

            D::Field(r, fs) if fs.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyField(r), ds)
            }
            D::Field(_, fs) => {
                let mut out = Vec::new();
                for f in fs.into_vec() {
                    let r = f.range();
                    match f {
                        D::FieldSig(b) => {
                            let b = *b;
                            out.push(NiceDeclaration::NiceField(
                                r,
                                Box::new(NiceField {
                                    access: Access::PublicAccess,
                                    is_abstract: IsAbstract::ConcreteDef,
                                    instance: b.instance,
                                    tactic: b.tactic,
                                    name: b.name,
                                    ty: b.ty,
                                }),
                            ));
                        }
                        d => {
                            return self.n.declaration_exception(
                                DeclarationException_::WrongContentBlock(
                                    KindOfBlock::FieldBlock,
                                    d.range(),
                                ),
                            );
                        }
                    }
                }
                Ok(out)
            }

            D::DataSig(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                let uc = self.n.state.uni_chk;
                self.n.add_lone_sig(
                    r.clone(),
                    b.name.clone(),
                    DataRecOrFun::DataName {
                        pos_check: pc,
                        uni_check: uc,
                    },
                )?;
                let erased = b.erased;
                self.data_or_rec(
                    pc,
                    uc,
                    ForceRecordEta::NoForceRecordEta,
                    &mk_data_def,
                    &move |r, p, a, pc, uc, _eta, x, tel, t| {
                        mk_data_sig(r, erased.clone(), p, a, pc, uc, x, tel, t)
                    },
                    &|s, cs| s.nice_axioms(KindOfBlock::DataBlock, cs),
                    r,
                    b.name,
                    Some((b.params, b.ty)),
                    None,
                )
            }

            D::Data(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                let uc = self.n.state.uni_chk;
                let erased = b.erased;
                let defpars = parameters_to_def_parameters(b.params.clone());
                self.data_or_rec(
                    pc,
                    uc,
                    ForceRecordEta::NoForceRecordEta,
                    &mk_data_def,
                    &move |r, p, a, pc, uc, _eta, x, tel, t| {
                        mk_data_sig(r, erased.clone(), p, a, pc, uc, x, tel, t)
                    },
                    &|s, cs| s.nice_axioms(KindOfBlock::DataBlock, cs),
                    r,
                    b.name,
                    Some((b.params, b.ty)),
                    Some((defpars, b.constructors.into_vec())),
                )
            }

            D::DataDef(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                // Andreas, 2018-10-27, issue #3327: propagate
                // `{-# NO_UNIVERSE_CHECK #-}` from signature to definition.  The
                // universe check is performed if both the current value of
                // `universeCheckPragma` AND the one from the signature say so.
                let uc = self.n.state.uni_chk;
                let (pc, uc) = match self.retrieve_type_sig(
                    DataRecOrFun::DataName {
                        pos_check: pc,
                        uni_check: uc,
                    },
                    &b.name,
                )? {
                    DataRecOrFun::DataName {
                        pos_check,
                        uni_check,
                    } => (pos_check, uni_check),
                    _ => unreachable!("retrieveTypeSig returned a non-data kind"),
                };
                let defpars = self.nice_def_parameters(DataOrRecord::IsData, b.params)?;
                self.data_or_rec(
                    pc,
                    uc,
                    ForceRecordEta::NoForceRecordEta,
                    &mk_data_def,
                    &|r, p, a, pc, uc, _eta, x, tel, t| {
                        mk_data_sig(r, default_erased(), p, a, pc, uc, x, tel, t)
                    },
                    &|s, cs| s.nice_axioms(KindOfBlock::DataBlock, cs),
                    r,
                    b.name,
                    None,
                    Some((defpars, b.constructors.into_vec())),
                )
            }

            D::RecordSig(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                let uc = self.n.state.uni_chk;
                let eta = self.n.state.force_eta;
                self.n.add_lone_sig(
                    r.clone(),
                    b.name.clone(),
                    DataRecOrFun::RecName {
                        pos_check: pc,
                        uni_check: uc,
                        force_eta: eta,
                    },
                )?;
                Ok(vec![NiceDeclaration::NiceRecSig(
                    r,
                    Box::new(NiceRecSig {
                        erased: b.erased,
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        pos_check: pc,
                        uni_check: uc,
                        force_eta: eta,
                        name: b.name,
                        params: b.params,
                        ty: b.ty,
                    }),
                )])
            }

            D::Record(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                let uc = self.n.state.uni_chk;
                let eta = self.n.state.force_eta;
                let erased = b.erased;
                let dir = b.directives.into_vec();
                let defpars = parameters_to_def_parameters(b.params.clone());
                self.data_or_rec(
                    pc,
                    uc,
                    eta,
                    &move |r, o, a, pc, uc, eta, x, tel, cs| {
                        mk_rec_def(r, o, a, pc, uc, eta, x, dir.clone(), tel, cs)
                    },
                    &move |r, p, a, pc, uc, eta, x, tel, t| {
                        mk_rec_sig(r, erased.clone(), p, a, pc, uc, eta, x, tel, t)
                    },
                    &|_, cs| Ok(cs),
                    r,
                    b.name,
                    Some((b.params, b.ty)),
                    Some((defpars, b.decls.into_vec())),
                )
            }

            D::RecordDef(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                // Andreas, 2018-10-27, issue #3327: see `DataDef`.
                let uc = self.n.state.uni_chk;
                let eta = self.n.state.force_eta;
                let (pc, uc, eta) = match self.retrieve_type_sig(
                    DataRecOrFun::RecName {
                        pos_check: pc,
                        uni_check: uc,
                        force_eta: eta,
                    },
                    &b.name,
                )? {
                    DataRecOrFun::RecName {
                        pos_check,
                        uni_check,
                        force_eta,
                    } => (pos_check, uni_check, force_eta),
                    _ => unreachable!("retrieveTypeSig returned a non-record kind"),
                };
                let dir = b.directives.into_vec();
                let defpars =
                    self.nice_def_parameters(DataOrRecord::IsRecord(()), b.params)?;
                self.data_or_rec(
                    pc,
                    uc,
                    eta,
                    &move |r, o, a, pc, uc, eta, x, tel, cs| {
                        mk_rec_def(r, o, a, pc, uc, eta, x, dir.clone(), tel, cs)
                    },
                    &|r, p, a, pc, uc, eta, x, tel, t| {
                        mk_rec_sig(r, default_erased(), p, a, pc, uc, eta, x, tel, t)
                    },
                    &|_, cs| Ok(cs),
                    r,
                    b.name,
                    None,
                    Some((defpars, b.decls.into_vec())),
                )
            }

            D::Mutual(r, ds_) => {
                // The lone signatures encountered so far are not in scope for
                // the mutual definition.
                self.n.break_implicit_mutual_block(r.clone(), "`mutual` blocks")?;
                if ds_.is_empty() {
                    return self.just_warning(DeclarationWarning_::EmptyMutual(r), ds);
                }
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                Ok(self.mk_old_mutual(r, nds)?.into_iter().collect())
            }

            D::InterleavedMutual(r, ds_) => {
                self.n
                    .break_implicit_mutual_block(r.clone(), "`interleaved mutual` blocks")?;
                if ds_.is_empty() {
                    return self.just_warning(DeclarationWarning_::EmptyMutual(r), ds);
                }
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                Ok(self.mk_interleaved_mutual(r, nds)?.into_iter().collect())
            }

            D::Abstract(r, ds_) if ds_.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyAbstract(r), ds)
            }
            D::Abstract(r, ds_) => {
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                self.abstract_block(r, nds)
            }

            D::Private(r, Origin::UserWritten, ds_) if ds_.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyPrivate(r), ds)
            }
            D::Private(r, o, ds_) => {
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                self.private_block(r, o, nds)
            }

            D::InstanceB(r, ds_) if ds_.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyInstance(r), ds)
            }
            D::InstanceB(r, ds_) => {
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                self.instance_block(r, nds)
            }

            D::Macro(r, ds_) if ds_.is_empty() => {
                self.just_warning(DeclarationWarning_::EmptyMacro(r), ds)
            }
            D::Macro(r, ds_) => {
                let mut inner: VecDeque<Declaration> = ds_.into_vec().into();
                let nds = self.nice(&mut inner)?;
                self.macro_block(r, nds)
            }

            D::LoneConstructor(r, ds_) => {
                let axs = self.nice_axioms(KindOfBlock::ConstructorBlock, ds_.into_vec())?;
                self.constructor_block(r, axs)
            }

            D::Postulate(r, ds_) => {
                let axs = self.nice_axioms(KindOfBlock::PostulateBlock, ds_.into_vec())?;
                self.postulate_block(r, axs)
            }

            D::Primitive(r, ds_) => {
                let axs = self.nice_axioms(KindOfBlock::PrimitiveBlock, ds_.into_vec())?;
                self.primitive_block(r, axs)
            }

            D::Module(r, b) => {
                let b = *b;
                Ok(vec![NiceDeclaration::NiceModule(
                    r,
                    Box::new(NiceModule {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        erased: b.erased,
                        name: b.name,
                        telescope: b.telescope,
                        decls: b.decls.into_vec(),
                    }),
                )])
            }

            D::ModuleMacro(r, b) => {
                let b = *b;
                Ok(vec![NiceDeclaration::NiceModuleMacro(
                    r,
                    Box::new(NiceModuleMacro {
                        access: Access::PublicAccess,
                        erased: b.erased,
                        name: b.name,
                        application: b.application,
                        open: b.open,
                        directive: b.directive,
                    }),
                )])
            }

            // Fixity and syntax declarations and polarity pragmas have already
            // been processed.
            D::Infix(_) => Ok(Vec::new()),
            D::Syntax(_) => Ok(Vec::new()),

            D::PatternSyn(r, b) => {
                let b = *b;
                Ok(vec![NiceDeclaration::NicePatternSyn(
                    r,
                    Box::new(NicePatternSyn {
                        access: Access::PublicAccess,
                        name: b.name,
                        args: b.args.into_vec(),
                        pattern: b.pattern,
                    }),
                )])
            }

            D::Open(kwr, b) => {
                let b = *b;
                Ok(vec![NiceDeclaration::NiceOpen(
                    kwr,
                    Box::new(NiceOpen {
                        name: b.name,
                        directive: b.directive,
                    }),
                )])
            }

            D::Import(b) => {
                let b = *b;
                Ok(vec![NiceDeclaration::NiceImport(Box::new(NiceImport {
                    open: b.open,
                    kw: b.kw,
                    name: b.name,
                    as_or_args: b.as_or_args,
                    directive: b.directive,
                }))])
            }

            D::UnquoteDecl(r, b) => {
                let b = *b;
                let tc = self.n.state.term_chk.clone();
                let cc = self.n.state.cov_chk;
                Ok(vec![NiceDeclaration::NiceUnquoteDecl(
                    r,
                    Box::new(NiceUnquoteDecl {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        instance: IsInstance::NotInstanceDef,
                        term_check: tc,
                        cov_check: cc,
                        names: b.names.into_vec(),
                        expr: b.expr,
                    }),
                )])
            }

            D::UnquoteDef(r, b) => {
                let b = *b;
                let sigs: Vec<Name> = self.n.lone_funs().into_iter().map(|(x, _)| x).collect();
                let xs = b.names.into_vec();
                let missing: Vec<Name> =
                    xs.iter().filter(|x| !sigs.contains(x)).cloned().collect();
                if let Some(missing) = List1::from_vec(missing) {
                    return self.n.declaration_exception(
                        DeclarationException_::UnquoteDefRequiresSignature(missing),
                    );
                }
                for x in &xs {
                    self.n.remove_lone_sig(x);
                }
                Ok(vec![NiceDeclaration::NiceUnquoteDef(
                    r,
                    Box::new(NiceUnquoteDef {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        term_check: TerminationCheck::TerminationCheck,
                        cov_check: CoverageCheck::YesCoverageCheck,
                        names: xs,
                        expr: b.expr,
                    }),
                )])
            }

            D::UnquoteData(r, b) => {
                let b = *b;
                let pc = self.n.state.pos_chk;
                let uc = self.n.state.uni_chk;
                Ok(vec![NiceDeclaration::NiceUnquoteData(
                    r,
                    Box::new(NiceUnquoteData {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        pos_check: pc,
                        uni_check: uc,
                        name: b.name,
                        constructors: b.constructors.into_vec(),
                        expr: b.expr,
                    }),
                )])
            }

            D::Pragma(p) => {
                // Warn about unsafe pragmas unless we are in a builtin module.
                if self.n.env.safe_but_not_builtin {
                    if let Some(w) = unsafe_pragma(&p) {
                        self.n.declaration_warning(w);
                    }
                }
                self.nice_pragma(*p, ds)
            }

            D::Opaque(r, ds_) => {
                self.n.break_implicit_mutual_block(r.clone(), "`opaque` blocks")?;

                // Split the enclosed declarations into an initial run of
                // `unfolding` statements and the rest of the body.
                let mut unfoldings: Vec<QName> = Vec::new();
                let mut body: VecDeque<Declaration> = VecDeque::new();
                let mut in_prefix = true;
                for d in ds_.into_vec() {
                    match d {
                        D::Unfolding(_, ns) if in_prefix => unfoldings.extend(ns.into_vec()),
                        d => {
                            in_prefix = false;
                            body.push_back(d);
                        }
                    }
                }

                // The body of an `opaque` definition can have mutual recursion
                // by interleaving type signatures and definitions, just like the
                // body of a module.
                let decls0 = self.nice(&mut body)?;
                let ps = self.n.take_lone_sigs();
                let decls = self.n.turn_lone_signatures_into_axioms(decls0, ps);
                let body = self.infer_mutual_blocks(decls)?;
                Ok(vec![NiceDeclaration::NiceOpaque(
                    r,
                    Box::new(NiceOpaque {
                        unfolding: unfoldings,
                        decls: body,
                    }),
                )])
            }

            D::Unfolding(r, _) => self
                .n
                .declaration_exception(DeclarationException_::UnfoldingOutsideOpaque(r)),
        }
    }

    /// `justWarning`: warn, and move on to the next declaration.
    #[track_caller]
    fn just_warning(
        &mut self,
        w: DeclarationWarning_,
        ds: &mut VecDeque<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        self.n.declaration_warning(w);
        self.nice1(ds)
    }
}

/* ========================================================================== */
/* Constructors for the data/record helper                                    */
/* ========================================================================== */

#[allow(clippy::too_many_arguments)]
fn mk_data_def(
    r: Range,
    o: Origin,
    a: IsAbstract,
    pc: PositivityCheck,
    uc: UniverseCheck,
    _eta: ForceRecordEta,
    x: Name,
    tel: DefParameters,
    cs: Vec<NiceConstructor>,
) -> NiceDeclaration {
    NiceDeclaration::NiceDataDef(
        r,
        Box::new(NiceDataDef {
            origin: o,
            is_abstract: a,
            pos_check: pc,
            uni_check: uc,
            name: x,
            params: tel,
            constructors: cs,
        }),
    )
}

#[allow(clippy::too_many_arguments)]
fn mk_data_sig(
    r: Range,
    erased: Erased,
    p: Access,
    a: IsAbstract,
    pc: PositivityCheck,
    uc: UniverseCheck,
    x: Name,
    tel: Parameters,
    t: Expr,
) -> NiceDeclaration {
    NiceDeclaration::NiceDataSig(
        r,
        Box::new(NiceDataSig {
            erased,
            access: p,
            is_abstract: a,
            pos_check: pc,
            uni_check: uc,
            name: x,
            params: tel,
            ty: t,
        }),
    )
}

#[allow(clippy::too_many_arguments)]
fn mk_rec_def(
    r: Range,
    o: Origin,
    a: IsAbstract,
    pc: PositivityCheck,
    uc: UniverseCheck,
    eta: ForceRecordEta,
    x: Name,
    dir: Vec<RecordDirective>,
    tel: DefParameters,
    cs: Vec<Declaration>,
) -> NiceDeclaration {
    NiceDeclaration::NiceRecDef(
        r,
        Box::new(NiceRecDef {
            origin: o,
            is_abstract: a,
            pos_check: pc,
            uni_check: uc,
            force_eta: eta,
            name: x,
            directives: dir,
            params: tel,
            decls: cs,
        }),
    )
}

#[allow(clippy::too_many_arguments)]
fn mk_rec_sig(
    r: Range,
    erased: Erased,
    p: Access,
    a: IsAbstract,
    pc: PositivityCheck,
    uc: UniverseCheck,
    eta: ForceRecordEta,
    x: Name,
    tel: Parameters,
    t: Expr,
) -> NiceDeclaration {
    NiceDeclaration::NiceRecSig(
        r,
        Box::new(NiceRecSig {
            erased,
            access: p,
            is_abstract: a,
            pos_check: pc,
            uni_check: uc,
            force_eta: eta,
            name: x,
            params: tel,
            ty: t,
        }),
    )
}

/* ========================================================================== */
/* Pragmas                                                                    */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `nicePragma`: some pragmas attach to the following declarations.
    fn nice_pragma(
        &mut self,
        p: Pragma,
        ds: &mut VecDeque<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        use Pragma as P;
        match p {
            P::TerminationCheckPragma(r, m)
                if matches!(*m, TerminationCheck::NoTerminationCheck) =>
            {
                // This pragma has been deprecated in favour of
                // `(NON_)TERMINATING`.  We warn the user about it and then
                // assume the function is `NON_TERMINATING`.
                self.n
                    .declaration_warning(DeclarationWarning_::PragmaNoTerminationCheck(r.clone()));
                self.nice_pragma(
                    P::TerminationCheckPragma(r, Box::new(TerminationCheck::NonTerminating)),
                    ds,
                )
            }

            P::TerminationCheckPragma(r, m)
                if matches!(*m, TerminationCheck::TerminationMeasure(..)) =>
            {
                let TerminationCheck::TerminationMeasure(_, x) = *m else {
                    unreachable!()
                };
                if can_have_termination_measure(ds) {
                    let tc = TerminationCheck::TerminationMeasure(r, x);
                    self.with_termination_check_pragma(tc, ds)
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidTerminationCheckPragma(r));
                    self.nice1(ds)
                }
            }

            P::TerminationCheckPragma(r, tc) => {
                if can_have_termination_check_pragma(ds) {
                    self.with_termination_check_pragma(*tc, ds)
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidTerminationCheckPragma(r));
                    self.nice1(ds)
                }
            }

            P::NoCoverageCheckPragma(r) => {
                if can_have_coverage_check_pragma(ds) {
                    let old = std::mem::replace(
                        &mut self.n.state.cov_chk,
                        CoverageCheck::NoCoverageCheck,
                    );
                    let out = self.nice1(ds);
                    self.n.state.cov_chk = old;
                    out
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidCoverageCheckPragma(r));
                    self.nice1(ds)
                }
            }

            P::CatchallPragma(r) => {
                if can_have_catchall_pragma(ds) {
                    let old = std::mem::replace(
                        &mut self.n.state.catchall,
                        Catchall::YesCatchall(r),
                    );
                    let out = self.nice1(ds);
                    self.n.state.catchall = old;
                    out
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidCatchallPragma(r));
                    self.nice1(ds)
                }
            }

            P::NoPositivityCheckPragma(r) => {
                if can_have_no_positivity_check_pragma(ds) {
                    let old = std::mem::replace(
                        &mut self.n.state.pos_chk,
                        PositivityCheck::NoPositivityCheck,
                    );
                    let out = self.nice1(ds);
                    self.n.state.pos_chk = old;
                    out
                } else {
                    self.n.declaration_warning(
                        DeclarationWarning_::InvalidNoPositivityCheckPragma(r),
                    );
                    self.nice1(ds)
                }
            }

            P::NoUniverseCheckPragma(r) => {
                if can_have_no_universe_check_pragma(ds) {
                    let old = std::mem::replace(
                        &mut self.n.state.uni_chk,
                        UniverseCheck::NoUniverseCheck,
                    );
                    let out = self.nice1(ds);
                    self.n.state.uni_chk = old;
                    out
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidNoUniverseCheckPragma(r));
                    self.nice1(ds)
                }
            }

            P::EtaEqualityPragma(r) => {
                if can_have_eta_equality_pragma(ds) {
                    let old = std::mem::replace(
                        &mut self.n.state.force_eta,
                        ForceRecordEta::YesForceRecordEta,
                    );
                    let out = self.nice1(ds);
                    self.n.state.force_eta = old;
                    out
                } else {
                    self.n
                        .declaration_warning(DeclarationWarning_::InvalidEtaEqualityPragma(r));
                    self.nice1(ds)
                }
            }

            // Polarity pragmas have been handled with fixity declarations, and
            // can be deleted.
            P::PolarityPragma(..) => Ok(Vec::new()),

            // The other pragmas are less context-sensitive, so there is nothing
            // to do.
            p @ (P::BuiltinPragma(..)
            | P::CompilePragma(..)
            | P::DisplayPragma(..)
            | P::EtaPragma(..)
            | P::ForeignPragma(..)
            | P::ImpossiblePragma(..)
            | P::InjectiveForInferencePragma(..)
            | P::InjectivePragma(..)
            | P::InlinePragma(..)
            | P::NotProjectionLikePragma(..)
            | P::OptionsPragma(..)
            | P::OverlapPragma(..)
            | P::RewritePragma(..)
            | P::StaticPragma(..)
            | P::WarningOnImport(..)
            | P::WarningOnUsage(..)) => Ok(vec![NiceDeclaration::NicePragma(
                p.range(),
                Box::new(p),
            )]),
        }
    }

    fn with_termination_check_pragma(
        &mut self,
        tc: TerminationCheck,
        ds: &mut VecDeque<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let old = std::mem::replace(&mut self.n.state.term_chk, tc);
        let out = self.nice1(ds);
        self.n.state.term_chk = old;
        out
    }
}

/// A pragma that attaches to the following declaration.
fn is_attached_pragma(p: &Pragma) -> bool {
    matches!(
        p,
        Pragma::TerminationCheckPragma(..)
            | Pragma::CatchallPragma(..)
            | Pragma::NoPositivityCheckPragma(..)
            | Pragma::NoUniverseCheckPragma(..)
            | Pragma::EtaEqualityPragma(..)
    )
}

/// The `canHave*` family: walk past attached pragmas and look at the first real
/// declaration.
///
/// Deviation: upstream each of these is a recursive function over a list; here
/// they share one skipping loop over the deque.
fn skip_attached_pragmas(ds: &VecDeque<Declaration>) -> Option<&Declaration> {
    let mut it = ds.iter();
    loop {
        match it.next()? {
            Declaration::Pragma(p) if is_attached_pragma(p) => continue,
            d => return Some(d),
        }
    }
}

fn can_have_termination_measure(ds: &VecDeque<Declaration>) -> bool {
    matches!(skip_attached_pragmas(ds), Some(Declaration::TypeSig(_)))
}

fn can_have_termination_check_pragma(ds: &VecDeque<Declaration>) -> bool {
    match skip_attached_pragmas(ds) {
        Some(Declaration::Mutual(_, ds)) => ds.iter().any(can_have_termination_check_pragma1),
        Some(Declaration::TypeSig(_)) => true,
        Some(Declaration::FunClause(_)) => true,
        Some(Declaration::UnquoteDecl(..)) => true,
        _ => false,
    }
}

/// `canHaveTerminationCheckPragma . singleton`.
fn can_have_termination_check_pragma1(d: &Declaration) -> bool {
    match d {
        Declaration::Mutual(_, ds) => ds.iter().any(can_have_termination_check_pragma1),
        Declaration::TypeSig(_) | Declaration::FunClause(_) | Declaration::UnquoteDecl(..) => true,
        _ => false,
    }
}

fn can_have_coverage_check_pragma(ds: &VecDeque<Declaration>) -> bool {
    can_have_termination_check_pragma(ds)
}

fn can_have_catchall_pragma(ds: &VecDeque<Declaration>) -> bool {
    matches!(skip_attached_pragmas(ds), Some(Declaration::FunClause(_)))
}

fn can_have_no_positivity_check_pragma(ds: &VecDeque<Declaration>) -> bool {
    match skip_attached_pragmas(ds) {
        Some(Declaration::Mutual(_, ds)) => ds.iter().any(can_have_no_positivity_check_pragma1),
        Some(d) => is_data_or_record_decl(d),
        None => false,
    }
}

fn can_have_no_positivity_check_pragma1(d: &Declaration) -> bool {
    match d {
        Declaration::Mutual(_, ds) => ds.iter().any(can_have_no_positivity_check_pragma1),
        d => is_data_or_record_decl(d),
    }
}

fn is_data_or_record_decl(d: &Declaration) -> bool {
    matches!(
        d,
        Declaration::Data(..)
            | Declaration::DataSig(..)
            | Declaration::DataDef(..)
            | Declaration::Record(..)
            | Declaration::RecordSig(..)
            | Declaration::RecordDef(..)
    )
}

fn can_have_no_universe_check_pragma(ds: &VecDeque<Declaration>) -> bool {
    skip_attached_pragmas(ds).is_some_and(is_data_or_record_decl)
}

fn can_have_eta_equality_pragma(ds: &VecDeque<Declaration>) -> bool {
    matches!(
        skip_attached_pragmas(ds),
        Some(Declaration::Record(..) | Declaration::RecordSig(..) | Declaration::RecordDef(..))
    )
}

/* ========================================================================== */
/* Data and record declarations                                               */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `retrieveTypeSig`: remove the data or record type signature, using its
    /// positivity check / universe check information to refine the given one.
    fn retrieve_type_sig(&mut self, k: DataRecOrFun, x: &Name) -> NiceResult<DataRecOrFun> {
        let Some(k2) = self.n.get_sig(x) else {
            return Ok(k);
        };
        self.n.remove_lone_sig(x);
        match k.clone().merge(k2.clone()) {
            Some(k) => Ok(k),
            None => self.n.declaration_exception(DeclarationException_::WrongDefinition(
                x.clone(),
                k2,
                k,
            )),
        }
    }

    /// `dataOrRec`.
    ///
    /// `mk_def` constructs the definition, `mk_sig` the signature and `nice_d`
    /// checks the constructors.  If `mt` is `Some` a signature is created; if
    /// `mcs` is `Some` a definition body is created.
    #[allow(clippy::too_many_arguments)]
    fn data_or_rec<D>(
        &mut self,
        pc: PositivityCheck,
        uc: UniverseCheck,
        eta: ForceRecordEta,
        mk_def: &dyn Fn(
            Range,
            Origin,
            IsAbstract,
            PositivityCheck,
            UniverseCheck,
            ForceRecordEta,
            Name,
            DefParameters,
            Vec<D>,
        ) -> NiceDeclaration,
        mk_sig: &dyn Fn(
            Range,
            Access,
            IsAbstract,
            PositivityCheck,
            UniverseCheck,
            ForceRecordEta,
            Name,
            Parameters,
            Expr,
        ) -> NiceDeclaration,
        nice_d: &dyn Fn(&mut Self, Vec<Declaration>) -> NiceResult<Vec<D>>,
        r: Range,
        x: Name,
        mt: Option<(Parameters, Expr)>,
        mcs: Option<(DefParameters, Vec<Declaration>)>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mds = match mcs {
            None => None,
            Some((tel, cs)) => Some((tel, nice_d(self, cs)?)),
        };
        // We set the origin to `UserWritten` if the user split the data/record
        // herself, and to `Inserted` if she wrote a single declaration that we
        // are splitting up here.  We distinguish these because the scoping rules
        // for generalizable variables differ in these cases.
        let o = if mt.is_some() && mds.is_some() {
            Origin::Inserted
        } else {
            Origin::UserWritten
        };
        let mut out = Vec::new();
        if let Some((tel, t)) = mt {
            out.push(mk_sig(
                x.range().fuse(&t.range()),
                Access::PublicAccess,
                IsAbstract::ConcreteDef,
                pc,
                uc,
                eta,
                x.clone(),
                tel,
                t,
            ));
        }
        if let Some((tel, cs)) = mds {
            // If a type is given, we have to delete the types in `tel` for the
            // data definition, lest we duplicate them.  And also drop modalities
            // (issue #1886).
            out.push(mk_def(
                r,
                o,
                IsAbstract::ConcreteDef,
                pc,
                uc,
                eta,
                x,
                tel,
                cs,
            ));
        }
        Ok(out)
    }

    /// `niceAxioms`: translate axioms.
    fn nice_axioms(
        &mut self,
        b: KindOfBlock,
        ds: Vec<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut out = Vec::new();
        for d in ds {
            out.extend(self.nice_axiom(b, d)?);
        }
        Ok(out)
    }

    fn nice_axiom(
        &mut self,
        b: KindOfBlock,
        d: Declaration,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        // `private` is not allowed for constructors.
        let private_allowed = match b {
            KindOfBlock::PrimitiveBlock | KindOfBlock::PostulateBlock => true,
            KindOfBlock::DataBlock | KindOfBlock::ConstructorBlock => false,
            // We do not handle `field` blocks here.
            KindOfBlock::FieldBlock => unreachable!("niceAxioms on a field block"),
        };
        let r = d.range();
        match d {
            Declaration::TypeSig(sig) => {
                let sig = *sig;
                self.drop_tactic(&sig.tactic);
                let rel = self.drop_rew(sig.info);
                Ok(vec![NiceDeclaration::Axiom(
                    r,
                    Box::new(Axiom {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        instance: IsInstance::NotInstanceDef,
                        info: rel,
                        name: sig.name,
                        ty: sig.ty,
                    }),
                )])
            }
            // `instance` and `private` blocks mix well with other blocks.
            Declaration::InstanceB(kwr, ds) => {
                let axs = self.nice_axioms(b, ds.into_vec())?;
                self.instance_block(kwr, axs)
            }
            Declaration::Private(kwr, o, ds) if private_allowed => {
                let axs = self.nice_axioms(b, ds.into_vec())?;
                self.private_block(kwr, o, axs)
            }
            // `data _ where`, `postulate` and `primitive` blocks exclude each
            // other.
            Declaration::Pragma(p) if matches!(*p, Pragma::RewritePragma(..)) => {
                Ok(vec![NiceDeclaration::NicePragma(p.range(), p)])
            }
            Declaration::Pragma(p) if matches!(*p, Pragma::OverlapPragma(..)) => {
                Ok(vec![NiceDeclaration::NicePragma(p.range(), p)])
            }
            d => self
                .n
                .declaration_exception(DeclarationException_::WrongContentBlock(b, d.range())),
        }
    }

    /// `constructorBlock`.
    fn constructor_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        if ds.is_empty() {
            self.n
                .declaration_warning(DeclarationWarning_::EmptyConstructor(r));
            return Ok(Vec::new());
        }
        Ok(vec![NiceDeclaration::NiceLoneConstructor(r, ds)])
    }

    /// `postulateBlock`.
    fn postulate_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        if ds.is_empty() {
            self.n
                .declaration_warning(DeclarationWarning_::EmptyPostulate(r));
            return Ok(Vec::new());
        }
        Ok(ds)
    }

    /// `primitiveBlock`.
    fn primitive_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        if ds.is_empty() {
            self.n
                .declaration_warning(DeclarationWarning_::EmptyPrimitive(r));
            return Ok(Vec::new());
        }
        ds.into_iter().map(|d| self.to_prim(d)).collect()
    }

    /// `toPrim`.
    fn to_prim(&mut self, d: NiceDeclaration) -> NiceResult<NiceDeclaration> {
        let NiceDeclaration::Axiom(r, b) = d else {
            unreachable!("toPrim on a non-axiom")
        };
        let b = *b;
        if let IsInstance::InstanceDef(kwr) = b.instance {
            self.n
                .declaration_warning(DeclarationWarning_::UselessInstance(kwr));
        }
        Ok(NiceDeclaration::PrimitiveFunction(
            r,
            Box::new(PrimitiveFunction {
                access: b.access,
                is_abstract: b.is_abstract,
                name: b.name,
                ty: Arg::new(b.info, b.ty),
            }),
        ))
    }
}
