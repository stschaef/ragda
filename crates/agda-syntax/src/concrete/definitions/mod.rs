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

pub use crate::concrete::fixity::Fixities;
pub use errors::{
    unsafe_pragma, DeclarationException, DeclarationException_, DeclarationWarning,
    DeclarationWarning_, OpenOrImport,
};
pub use monad::{run_nice, Nice, NiceEnv, NiceResult, NiceWarnings};
pub use types::{
    decl_name, Clause, DataRecOrFun, InMutual, KindOfBlock, Measure, NiceConstructor,
    NiceDeclaration, NiceTypeSignature, TerminationCheck,
};

use crate::common::{
    default_arg_info, default_erased, is_rewrite, same_modality, visible, Access, Arg, ArgInfo,
    Catchall, CoverageCheck, DataOrRecord, DataOrRecord_, Erased, ForceRecordEta, Hiding,
    IsAbstract, IsInstance, IsMacro, KwRange, LensHiding, LensQuantity, LensRewriteAnn, Null,
    Origin, PositivityCheck, RewriteAnn, UniverseCheck,
};
use crate::concrete::definitions::monad::{lone_sigs_from_lone_names, LoneSigs};
use crate::concrete::definitions::types::{
    Axiom, DeclNum, FunDef, FunSig, InferredMutual, InterleavedDecl, InterleavedState,
    MutualChecks, NiceDataDef, NiceDataSig, NiceField, NiceFunClause, NiceGeneralize, NiceImport,
    NiceModule, NiceModuleMacro, NiceMutual, NiceOpaque, NiceOpen, NicePatternSyn, NiceRecDef,
    NiceRecSig, NiceUnquoteData, NiceUnquoteDecl, NiceUnquoteDef, PrimitiveFunction,
};
use crate::concrete::name::{IsNoName, Name, QName};
use crate::concrete::pattern::{
    count_unexpanded_ellipses, fill_ellipsis, has_ellipsis, number_of_with_patterns,
    pattern_qnames, IsEllipsis,
};
use crate::concrete::{
    def_parameters_to_parameters, expr_to_pattern_with_holes, is_single_identifier_p,
    parameters_to_def_parameters, parameters_to_telescope, return_expr, Declaration, DefParameters,
    Expr, Parameters, Pattern, Pragma, RecordDirective, TacticAttribute, WhereClause,
};
use crate::fixity::Fixity_;
use crate::notation::string_parts;
use crate::position::{fuse_ranges, HasRange, KillRange, Range, SetRange};
use agda_utils::List1;
use std::collections::{BTreeSet, VecDeque};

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
    use crate::common::TerminationCheck::{
        NoTerminationCheck, NonTerminating, Terminating, TerminationCheck as TCheck,
        TerminationMeasure,
    };
    let failure = |r: &Range| -> NiceResult<TerminationCheck> {
        Err(Box::new(DeclarationException::new(
            DeclarationException_::InvalidMeasureMutual(r.clone()),
        )))
    };
    Ok(match (tc, tc2) {
        (TCheck, tc2) => tc2,
        (tc, TCheck) => tc,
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
            DataRecOrFun::FunName(ArgInfo::default(), b.term_check.clone(), b.cov_check),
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
                let defpars = self.nice_def_parameters(DataOrRecord::IsRecord(()), b.params)?;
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
                self.n
                    .break_implicit_mutual_block(r.clone(), "`mutual` blocks")?;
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
                let missing: Vec<Name> = xs.iter().filter(|x| !sigs.contains(x)).cloned().collect();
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
                self.n
                    .break_implicit_mutual_block(r.clone(), "`opaque` blocks")?;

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
                    let old =
                        std::mem::replace(&mut self.n.state.catchall, Catchall::YesCatchall(r));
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

            // Upstream `Definitions.hs:620`.  Context-sensitive, like
            // `NoUniverseCheckPragma` above: it attaches to a following record
            // declaration, and warns if there is none to attach to.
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
            | P::WarningOnUsage(..)) => {
                Ok(vec![NiceDeclaration::NicePragma(p.range(), Box::new(p))])
            }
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
    // FIXME(concrete::Pragma): `Pragma::EtaEqualityPragma` is missing from the
    // Rust enum; upstream also counts it as attached.
    matches!(
        p,
        Pragma::TerminationCheckPragma(..)
            | Pragma::CatchallPragma(..)
            | Pragma::NoPositivityCheckPragma(..)
            | Pragma::NoUniverseCheckPragma(..)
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

/// FIXME(concrete::Pragma): unused until `Pragma::EtaEqualityPragma` exists.
#[allow(dead_code)]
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
            None => self
                .n
                .declaration_exception(DeclarationException_::WrongDefinition(x.clone(), k2, k)),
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

    fn nice_axiom(&mut self, b: KindOfBlock, d: Declaration) -> NiceResult<Vec<NiceDeclaration>> {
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

/* ========================================================================== */
/* Function clauses                                                           */
/* ========================================================================== */

impl Nicifier<'_> {
    /// The `FunClause` case of `nice1`.
    ///
    /// `d` is the clause that was just popped off `ds`; it is pushed back so
    /// that `d : ds` — which upstream spans over — is one contiguous sequence.
    fn nice_fun_clause(
        &mut self,
        d: Declaration,
        ds: &mut VecDeque<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let Declaration::FunClause(fc) = &d else {
            unreachable!("niceFunClause on a non-clause")
        };
        let ai = fc.info.clone();
        let lhs = fc.lhs.clone();

        let term_check = self.n.state.term_chk.clone();
        let cov_check = self.n.state.cov_chk;
        let catchall = self.n.pop_catchall_pragma();
        // For each type signature `x` waiting for clauses, we try if we have
        // some clauses for `x`.
        let xs = self.n.lone_funs();

        ds.push_front(d);

        let mut candidates: Vec<(Name, Arg<Name>, usize)> = Vec::new();
        for (x, ax) in xs {
            // Anonymous declarations only have one clause each!
            let fits = if x.is_no_name() {
                1
            } else {
                let fix = self.fixs.get(&x);
                ds.iter()
                    .take_while(|e| could_be_fun_clause_of(fix, &x, e))
                    .count()
            };
            if fits >= 1 {
                candidates.push((x, ax, fits));
            }
        }

        match candidates.len() {
            // Case: the clauses match none of the signatures.
            0 => {
                let d = ds.pop_front().expect("just pushed");
                if lhs.rewrite_eqn.is_empty() && lhs.with_expr.is_empty() {
                    // Subcase: the lhs is a single identifier (potentially
                    // anonymous).  Treat it as a function clause without a type
                    // signature.
                    if let Some(x) = is_single_identifier_p(&lhs.original_pattern) {
                        let mut ai = ai;
                        ai.origin = Origin::Inserted;
                        // A fun def without a type signature can have modality.
                        return self.mk_fun_def(
                            ai,
                            term_check,
                            cov_check,
                            x,
                            None,
                            List1::singleton(d),
                        );
                    }
                }
                // Subcase: the lhs is a proper pattern.  This could be a
                // let-pattern binding.  Pass it on; a missing type signature
                // error might be raised in ConcreteToAbstract.
                let r = d.range();
                Ok(vec![NiceDeclaration::NiceFunClause(
                    r,
                    Box::new(NiceFunClause {
                        access: Access::PublicAccess,
                        is_abstract: IsAbstract::ConcreteDef,
                        term_check,
                        cov_check,
                        catchall,
                        decl: d,
                    }),
                )])
            }

            // Case: the clauses match exactly one of the signatures.
            1 => {
                let (x, ax, k) = candidates.pop().expect("length checked");
                // `x'` is the unique version of an anonymous `x`.
                let info = ax.info;
                let x_ = ax.thing;
                self.n.remove_lone_sig(&x);
                let fits: Vec<Declaration> = ds.drain(..k).collect();
                let fits = List1::from_vec(fits).expect("at least one clause");
                let r = fuse_ranges(fits.iter().map(HasRange::range));
                let expanded = self.expand_ellipsis1(fits.clone())?;
                let cs = self.mk_clauses1(&info, &x_, expanded, Catchall::empty())?;
                Ok(vec![NiceDeclaration::FunDef(
                    r,
                    Box::new(FunDef {
                        decls: fits,
                        is_abstract: IsAbstract::ConcreteDef,
                        instance: IsInstance::NotInstanceDef,
                        term_check,
                        cov_check,
                        name: x_,
                        clauses: cs,
                    }),
                )])
            }

            // Case: the clauses match more than one signature (ambiguity).
            // "ambiguous function clause; cannot assign it uniquely to one type
            // signature"
            _ => {
                let mut names: Vec<Name> = candidates.into_iter().map(|(x, _, _)| x).collect();
                names.reverse();
                let names = List1::from_vec(names).expect("at least two candidates");
                self.n
                    .declaration_exception(DeclarationException_::AmbiguousFunClauses(
                        Box::new(lhs),
                        names,
                    ))
            }
        }
    }

    /// `mkFunDef`: create a function definition.
    fn mk_fun_def(
        &mut self,
        info: ArgInfo,
        term_check: TerminationCheck,
        cov_check: CoverageCheck,
        x: Name,
        mt: Option<Expr>,
        ds0: List1<Declaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let ds = self.expand_ellipsis1(ds0.clone())?;
        let cs = self.mk_clauses1(&info, &x, ds, Catchall::empty())?;
        let t = mt.unwrap_or_else(|| underscore(x.range()));
        let sig_range = x.range().fuse(&t.range());
        let def_range = fuse_ranges(ds0.iter().map(HasRange::range));
        Ok(vec![
            NiceDeclaration::FunSig(
                sig_range,
                Box::new(FunSig {
                    access: Access::PublicAccess,
                    is_abstract: IsAbstract::ConcreteDef,
                    instance: IsInstance::NotInstanceDef,
                    macro_: IsMacro::NotMacroDef,
                    info: info.clone(),
                    term_check: term_check.clone(),
                    cov_check,
                    name: x.clone(),
                    ty: t,
                }),
            ),
            NiceDeclaration::FunDef(
                def_range,
                Box::new(FunDef {
                    decls: ds0,
                    is_abstract: IsAbstract::ConcreteDef,
                    instance: IsInstance::NotInstanceDef,
                    term_check,
                    cov_check,
                    name: x,
                    clauses: cs,
                }),
            ),
        ])
    }

    /// `expandEllipsis`.
    fn expand_ellipsis(&mut self, ds: Vec<Declaration>) -> NiceResult<Vec<Declaration>> {
        match List1::from_vec(ds) {
            None => Ok(Vec::new()),
            Some(ds) => Ok(self.expand_ellipsis1(ds)?.into_vec()),
        }
    }

    /// `expandEllipsis1`.
    ///
    /// Search for the first clause that does not have an ellipsis (usually the
    /// very first one) and then use its lhs pattern to replace ellipses in the
    /// subsequent clauses (if any).
    fn expand_ellipsis1(&mut self, ds: List1<Declaration>) -> NiceResult<List1<Declaration>> {
        let (d, rest) = ds.into_head_tail();
        let Declaration::FunClause(fc) = &d else {
            unreachable!("expandEllipsis1 on a non-clause")
        };
        let p = fc.lhs.original_pattern.clone();
        let rest = if has_ellipsis(&p) {
            self.expand_ellipsis(rest)?
        } else {
            self.expand(p.kill_range(), rest)?
        };
        Ok(List1::cons(d, rest))
    }

    fn expand(&mut self, p: Pattern, ds: Vec<Declaration>) -> NiceResult<Vec<Declaration>> {
        let mut p = p;
        let mut out = Vec::with_capacity(ds.len());
        for d in ds {
            match d {
                d @ Declaration::Pragma(_)
                    if matches!(d.is_pragma(), Some(Pragma::CatchallPragma(_))) =>
                {
                    out.push(d);
                }
                Declaration::FunClause(fc) => {
                    let mut fc = *fc;
                    let p0 = fc.lhs.original_pattern;
                    let es_empty = fc.lhs.with_expr.is_empty();
                    match count_unexpanded_ellipses(&p0) {
                        n if n > 1 => {
                            return self.n.declaration_exception(
                                DeclarationException_::MultipleEllipses(Box::new(p0)),
                            );
                        }
                        1 => {
                            // Replace the ellipsis by `p`.
                            let q = p.clone();
                            let p1 = fill_ellipsis(p0, &mut |r| q.clone().set_range(r));
                            // If we have with-expressions then the following
                            // ellipses also get the additional patterns in `p0`.
                            let next = if es_empty {
                                p.clone()
                            } else {
                                p1.clone().kill_range()
                            };
                            fc.lhs.original_pattern = p1;
                            out.push(Declaration::FunClause(Box::new(fc)));
                            p = next;
                        }
                        _ => {
                            // We can have ellipses after a fun clause without
                            // one.  They refer to the last clause that introduced
                            // new with-expressions.  Same here: if we have new
                            // with-expressions, the next ellipses will refer to
                            // us.
                            //
                            // Andreas, Jesper, 2017-05-13, issue #2578: need to
                            // update the range also on the next with-patterns.
                            let next = if es_empty {
                                p.clone()
                            } else {
                                p0.clone().kill_range()
                            };
                            fc.lhs.original_pattern = p0;
                            out.push(Declaration::FunClause(Box::new(fc)));
                            p = next;
                        }
                    }
                }
                _ => unreachable!("expandEllipsis on a non-clause"),
            }
        }
        Ok(out)
    }

    /// `mkClauses1`.
    fn mk_clauses1(
        &mut self,
        info: &ArgInfo,
        x: &Name,
        ds: List1<Declaration>,
        ca: Catchall,
    ) -> NiceResult<List1<Clause>> {
        let cs = self.mk_clauses(info, x, ds.into_vec(), ca)?;
        Ok(List1::from_vec(cs).expect("mkClauses1: no clauses"))
    }

    /// `mkClauses`: turn function clauses into nice function clauses.
    ///
    /// `info` is the `ArgInfo` the clauses need to conform to.
    fn mk_clauses(
        &mut self,
        info: &ArgInfo,
        x: &Name,
        ds: Vec<Declaration>,
        catchall: Catchall,
    ) -> NiceResult<Vec<Clause>> {
        let mut catchall = catchall;
        let mut ds: VecDeque<Declaration> = ds.into();
        let mut out = Vec::new();
        loop {
            let Some(d) = ds.pop_front() else {
                return Ok(out);
            };
            match d {
                Declaration::Pragma(p) if matches!(*p, Pragma::CatchallPragma(_)) => {
                    let Pragma::CatchallPragma(r) = *p else {
                        unreachable!()
                    };
                    if ds.is_empty() {
                        // A CATCHALL pragma after the last clause is useless.
                        self.n
                            .declaration_warning(DeclarationWarning_::InvalidCatchallPragma(r));
                        return Ok(out);
                    }
                    // Warn about consecutive CATCHALL pragmas.
                    if !catchall.null() {
                        self.n
                            .declaration_warning(DeclarationWarning_::InvalidCatchallPragma(
                                r.clone(),
                            ));
                    }
                    catchall = Catchall::YesCatchall(r);
                }
                Declaration::FunClause(fc) => {
                    let fc = *fc;
                    let ai = self.check_modality(info, fc.info)?;
                    let ca = fc.catchall.append(std::mem::take(&mut catchall));
                    if fc.lhs.with_expr.is_empty() || has_ellipsis(&fc.lhs.original_pattern) {
                        out.push(Clause {
                            name: x.clone(),
                            catchall: ca,
                            info: ai,
                            lhs: fc.lhs,
                            rhs: fc.rhs,
                            where_clause: fc.where_clause,
                            with_clauses: Vec::new(),
                        });
                        continue;
                    }
                    // A clause is a subclause if its number of with-patterns is
                    // greater than or equal to the current number of
                    // with-patterns plus the number of with-arguments.
                    let num_with = number_of_with_patterns(&fc.lhs.original_pattern)
                        + fc.lhs.with_expr.iter().filter(|e| visible(*e)).count();
                    let k = sub_clauses(&ds, num_with);
                    if k == 0 {
                        return self.n.declaration_exception(
                            DeclarationException_::MissingWithClauses(x.clone(), Box::new(fc.lhs)),
                        );
                    }
                    let with_clauses: Vec<Declaration> = ds.drain(..k).collect();
                    let wcs = self.mk_clauses(info, x, with_clauses, Catchall::empty())?;
                    out.push(Clause {
                        name: x.clone(),
                        catchall: ca,
                        info: ai,
                        lhs: fc.lhs,
                        rhs: fc.rhs,
                        where_clause: fc.where_clause,
                        with_clauses: wcs,
                    });
                }
                _ => unreachable!("mkClauses on a non-clause"),
            }
        }
    }

    /// `checkModality`: conform the clause's modality to the authoritative one
    /// from the type signature.
    fn check_modality(&mut self, info: &ArgInfo, ai: ArgInfo) -> NiceResult<ArgInfo> {
        if ai.null() || same_modality(info, &ai) {
            Ok(ai)
        } else {
            self.n
                .declaration_warning(DeclarationWarning_::DivergentModalityInClause(
                    Box::new(info.clone()),
                    Box::new(ai),
                ));
            Ok(info.clone())
        }
    }
}

/// The `subClauses` helper of `mkClauses`: how many of the following
/// declarations belong to the with-block.
fn sub_clauses(ds: &VecDeque<Declaration>, num_with: usize) -> usize {
    let mut k = 0;
    // A trailing run of CATCHALL pragmas does not by itself start a with-block.
    let mut pending_pragmas = 0;
    for d in ds.iter() {
        match d {
            Declaration::FunClause(fc) => {
                let p0 = &fc.lhs.original_pattern;
                if p0.is_ellipsis() || number_of_with_patterns(p0) >= num_with {
                    k += pending_pragmas + 1;
                    pending_pragmas = 0;
                } else {
                    return k;
                }
            }
            Declaration::Pragma(p) if matches!(**p, Pragma::CatchallPragma(_)) => {
                pending_pragmas += 1;
            }
            _ => unreachable!("subClauses on a non-clause"),
        }
    }
    k
}

fn underscore(r: Range) -> Expr {
    Expr::Underscore(r, None)
}

/* ========================================================================== */
/* Recognising the clauses of a signature                                     */
/* ========================================================================== */

/// `couldBeCallOf`.
pub fn could_be_call_of(m_fixity: Option<&Fixity_>, x: &Name, p: &Pattern) -> bool {
    let pns = pattern_qnames(p);
    let x_strings = x.string_parts();
    let pat_strings: Vec<_> = pns
        .iter()
        .filter_map(|y| y.is_unqualified())
        .flat_map(|n| n.string_parts())
        .collect();

    // Is the first identifier in the patterns the function symbol?
    if let Some(y) = pns.first() {
        if y.is_unqualified() == Some(x) {
            return true;
        }
    }
    // Are the parts of `x` contained in `p`?
    if is_subsequence_of(&x_strings, &pat_strings) {
        return true;
    }
    // Looking for a mixfix function symbol.  (This also matches in the case of a
    // postfix operator.)
    match m_fixity {
        Some(fix) => {
            let not_strings = string_parts(&fix.notation);
            !not_strings.is_empty() && is_subsequence_of(&not_strings, &pat_strings)
        }
        // Not a notation, not the first identifier: give up.
        None => false,
    }
}

fn is_subsequence_of<T: PartialEq>(xs: &[T], ys: &[T]) -> bool {
    let mut it = ys.iter();
    xs.iter().all(|x| it.any(|y| y == x))
}

/// `couldBeFunClauseOf`: for finding clauses for a type signature in mutual
/// blocks.
pub fn could_be_fun_clause_of(m_fixity: Option<&Fixity_>, x: &Name, d: &Declaration) -> bool {
    match d {
        Declaration::Pragma(p) if matches!(**p, Pragma::CatchallPragma(_)) => true,
        Declaration::FunClause(fc) => {
            let p = &fc.lhs.original_pattern;
            has_ellipsis(p) || could_be_call_of(m_fixity, x, p)
        }
        _ => false,
    }
}

/// `couldBeNiceFunClauseOf`: for finding nice clauses for a type signature in
/// mutual blocks.
fn could_be_nice_fun_clause_of(
    m_fixity: Option<&Fixity_>,
    n: &Name,
    d: &NiceDeclaration,
) -> Option<(MutualChecks, Declaration)> {
    let NiceDeclaration::NiceFunClause(_, b) = d else {
        return None;
    };
    if !could_be_fun_clause_of(m_fixity, n, &b.decl) {
        return None;
    }
    Some((
        MutualChecks {
            termination: vec![b.term_check.clone()],
            coverage: vec![b.cov_check],
            positivity: Vec::new(),
        },
        b.decl.clone(),
    ))
}

/* ========================================================================== */
/* Interleaved mutual blocks                                                  */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `mkInterleavedMutual`: turn a new-style `interleaved mutual` block into a
    /// new-style mutual block by grouping the declarations in blocks.
    ///
    /// Returns a `NiceMutual` unless the block is empty.
    fn mk_interleaved_mutual(
        &mut self,
        kwr: KwRange,
        ds_: Vec<NiceDeclaration>,
    ) -> NiceResult<Option<NiceDeclaration>> {
        let r = kwr
            .range()
            .fuse(&fuse_ranges(ds_.iter().map(HasRange::range)));

        let mut st = InterleavedState::default();
        let other = self.group_by_blocks(&mut st, &kwr, ds_)?;

        let mut idecls = other;
        for (k, idecl) in std::mem::take(&mut st.mutual) {
            idecls.extend(self.interleaved_decl(k, idecl)?);
        }
        // `List.sortBy` is stable, and so is `sort_by_key`.
        idecls.sort_by_key(|(i, _)| *i);
        let decls0: Vec<NiceDeclaration> = idecls.into_iter().map(|(_, d)| d).collect();

        let ps = self.n.take_lone_sigs();
        let decls = self.n.turn_lone_signatures_into_axioms(decls0, ps);

        // Process the checks.
        let tc = combine_termination_checks(&r, st.checks.termination)?;
        let cc = combine_coverage_checks(st.checks.coverage);
        let pc = combine_positivity_checks(st.checks.positivity);

        Ok(List1::from_vec(decls).map(|decls| {
            NiceDeclaration::NiceMutual(
                kwr,
                Box::new(NiceMutual {
                    term_check: tc,
                    cov_check: cc,
                    pos_check: pc,
                    decls,
                }),
            )
        }))
    }

    /// `addType`.
    fn add_type(
        &mut self,
        st: &mut InterleavedState,
        n: Name,
        c: impl FnOnce(DeclNum) -> InterleavedDecl,
        mc: MutualChecks,
    ) -> NiceResult<()> {
        if let Some(y) = st.mutual.get(&n) {
            return self
                .n
                .declaration_exception(DeclarationException_::DuplicateDefinition(
                    n.clone(),
                    y.range(),
                ));
        }
        let i = st.current_decl_num;
        st.mutual.insert(n, c(i));
        st.checks = mc.appended(std::mem::take(&mut st.checks));
        st.current_decl_num = i + 1;
        Ok(())
    }

    /// `addFunType`.
    fn add_fun_type(&mut self, st: &mut InterleavedState, d: NiceDeclaration) -> NiceResult<()> {
        let NiceDeclaration::FunSig(_, b) = &d else {
            unreachable!("addFunType on a non-signature")
        };
        let (n, tc, cc) = (b.name.clone(), b.term_check.clone(), b.cov_check);
        let checks = MutualChecks {
            termination: vec![tc],
            coverage: vec![cc],
            positivity: Vec::new(),
        };
        self.add_type(
            st,
            n,
            move |i| InterleavedDecl::InterleavedFun {
                num: i,
                sig: d,
                fun_clauses: None,
            },
            checks,
        )
    }

    /// `addDataType`.
    fn add_data_type(&mut self, st: &mut InterleavedState, d: NiceDeclaration) -> NiceResult<()> {
        let NiceDeclaration::NiceDataSig(_, b) = &d else {
            unreachable!("addDataType on a non-signature")
        };
        let (n, pc) = (b.name.clone(), b.pos_check);
        let checks = MutualChecks {
            termination: Vec::new(),
            coverage: Vec::new(),
            positivity: vec![pc],
        };
        self.add_type(
            st,
            n,
            move |i| InterleavedDecl::InterleavedData {
                num: i,
                sig: d,
                data_cons: None,
            },
            checks,
        )
    }

    /// `addDataConstructors`.
    ///
    /// `known` is the data type the constructors belong to, together with the
    /// parameter telescope of the data definition.
    fn add_data_constructors(
        &mut self,
        st: &mut InterleavedState,
        known: Option<(Name, DefParameters)>,
        ds: Vec<NiceConstructor>,
    ) -> NiceResult<()> {
        // If we know the type's name, we can go ahead.
        if let Some((n, pars)) = known {
            let i = st.current_decl_num;
            match st.mutual.remove(&n) {
                Some(InterleavedDecl::InterleavedData {
                    num: i0,
                    sig,
                    data_cons,
                }) => {
                    self.n.remove_lone_sig(&n);
                    // Add the constructors to the existing ones (if any).
                    let (cs_, i_) = match data_cons {
                        None => ((i, List1::singleton((pars, ds))), i + 1),
                        Some((i1, ds1)) => {
                            let mut v = vec![(pars, ds)];
                            v.extend(ds1.into_vec());
                            ((i1, List1::from_vec(v).expect("non-empty")), i)
                        }
                    };
                    st.mutual.insert(
                        n,
                        InterleavedDecl::InterleavedData {
                            num: i0,
                            sig,
                            data_cons: Some(cs_),
                        },
                    );
                    st.current_decl_num = i_;
                }
                other => {
                    if let Some(other) = other {
                        st.mutual.insert(n.clone(), other);
                    }
                    self.n
                        .declaration_warning(DeclarationWarning_::MissingDataDeclaration(n));
                }
            }
            return Ok(());
        }

        // Otherwise we try to guess which data signature the constructor refers
        // to.
        let mut ds: VecDeque<NiceConstructor> = ds.into();
        while let Some(d) = ds.pop_front() {
            // Get the candidate data types that are in this interleaved mutual
            // block.
            let sigs: Vec<Name> = st
                .mutual
                .iter()
                .filter(|(_, d)| d.is_interleaved_data())
                .map(|(n, _)| n.clone())
                .collect();
            // Check whether this constructor matches any of them.
            match self.is_constructor(&sigs, &d) {
                Ok(n) => {
                    // If so, grab the whole block that may work and add it.
                    let one = [n.clone()];
                    let k = ds
                        .iter()
                        .take_while(|e| self.is_constructor(&one, e).is_ok())
                        .count();
                    let mut block = vec![d];
                    block.extend(ds.drain(..k));
                    self.add_data_constructors(st, Some((n, Box::new([]))), block)?;
                    // And then repeat the process for the rest of the block.
                }
                Err((n, ns)) => {
                    return self.n.declaration_exception(
                        DeclarationException_::AmbiguousConstructor(d.range(), n, ns),
                    );
                }
            }
        }
        Ok(())
    }

    /// `addFunDef`.
    fn add_fun_def(&mut self, st: &mut InterleavedState, d: NiceDeclaration) -> NiceResult<()> {
        let NiceDeclaration::FunDef(_, b) = d else {
            unreachable!("addFunDef on a non-definition")
        };
        let b = *b;
        let checks = MutualChecks {
            termination: vec![b.term_check],
            coverage: vec![b.cov_check],
            positivity: Vec::new(),
        };
        self.add_interleaved_fun(st, &b.name, b.decls, b.clauses, checks)
    }

    /// `addInterleavedFun`.
    fn add_interleaved_fun(
        &mut self,
        st: &mut InterleavedState,
        n: &Name,
        ds: List1<Declaration>,
        cs: List1<Clause>,
        checks_: MutualChecks,
    ) -> NiceResult<()> {
        let i = st.current_decl_num;
        match st.mutual.remove(n) {
            Some(InterleavedDecl::InterleavedFun {
                num: i0,
                sig,
                fun_clauses,
            }) => {
                let (cs_, i_) = match fun_clauses {
                    None => ((i, List1::singleton((ds, cs))), i + 1),
                    Some((i1, cs1)) => {
                        let mut v = vec![(ds, cs)];
                        v.extend(cs1.into_vec());
                        ((i1, List1::from_vec(v).expect("non-empty")), i)
                    }
                };
                st.mutual.insert(
                    n.clone(),
                    InterleavedDecl::InterleavedFun {
                        num: i0,
                        sig,
                        fun_clauses: Some(cs_),
                    },
                );
                st.checks = checks_.appended(std::mem::take(&mut st.checks));
                st.current_decl_num = i_;
                Ok(())
            }
            // A `FunDef` always comes after an existing `FunSig`.
            _ => unreachable!("addInterleavedFun without a signature"),
        }
    }

    /// `addFunClauses`.
    ///
    /// The front of `ds` is the `NiceFunClause` to attach.  Unlike upstream this
    /// does not recurse into `groupByBlocks`; the caller's loop continues with
    /// whatever is left in `ds`.
    fn add_fun_clauses(
        &mut self,
        st: &mut InterleavedState,
        ds: &mut VecDeque<NiceDeclaration>,
    ) -> NiceResult<Vec<(DeclNum, NiceDeclaration)>> {
        let NiceDeclaration::NiceFunClause(_, b) = ds.front().expect("non-empty") else {
            unreachable!("addFunClauses on a non-clause")
        };
        let (tc, cc) = (b.term_check.clone(), b.cov_check);
        let Declaration::FunClause(fc) = &b.decl else {
            unreachable!("NiceFunClause wrapping a non-clause")
        };
        let ai = fc.info.clone();
        let lhs = fc.lhs.clone();

        // Get the candidate functions that are in this interleaved mutual block.
        let sigs: Vec<Name> = st
            .mutual
            .iter()
            .filter(|(_, d)| d.is_interleaved_fun())
            .map(|(n, _)| n.clone())
            .collect();

        // Find the funsig candidates for the funclause of interest.
        let mut candidates: Vec<(Name, Vec<(MutualChecks, Declaration)>)> = Vec::new();
        for x in sigs {
            let fix = self.fixs.get(&x);
            let fits: Vec<(MutualChecks, Declaration)> = ds
                .iter()
                .map_while(|d| could_be_nice_fun_clause_of(fix, &x, d))
                .collect();
            if !fits.is_empty() {
                candidates.push((x, fits));
            }
        }

        match candidates.len() {
            // No candidate: keep the isolated fun clause, we'll complain about
            // it later.
            0 => {
                let nd = ds.pop_front().expect("non-empty");
                let i = st.current_decl_num;
                let check = MutualChecks {
                    termination: vec![tc],
                    coverage: vec![cc],
                    positivity: Vec::new(),
                };
                st.checks = check.appended(std::mem::take(&mut st.checks));
                st.current_decl_num = i + 1;
                Ok(vec![(i, nd)])
            }
            // Exactly one candidate: attach the funclause to the definition.
            1 => {
                let (n, fits0) = candidates.pop().expect("length checked");
                let k = fits0.len();
                ds.drain(..k);
                let mut checkss = MutualChecks::new();
                let mut fits = Vec::with_capacity(k);
                for (c, d) in fits0 {
                    checkss.append(c);
                    fits.push(d);
                }
                let fits = List1::from_vec(fits).expect("non-empty");
                let expanded = self.expand_ellipsis1(fits.clone())?;
                let cs = self.mk_clauses1(&ai, &n, expanded, Catchall::empty())?;
                self.add_interleaved_fun(st, &n, fits, cs, checkss)?;
                Ok(Vec::new())
            }
            // More than one candidate: fail, complaining about the ambiguity!
            _ => {
                let mut names: Vec<Name> = candidates.into_iter().map(|(x, _)| x).collect();
                names.reverse();
                let names = List1::from_vec(names).expect("at least two candidates");
                self.n
                    .declaration_exception(DeclarationException_::AmbiguousFunClauses(
                        Box::new(lhs),
                        names,
                    ))
            }
        }
    }

    /// `groupByBlocks`.
    fn group_by_blocks(
        &mut self,
        st: &mut InterleavedState,
        _kwr: &KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<(DeclNum, NiceDeclaration)>> {
        let mut ds: VecDeque<NiceDeclaration> = ds.into();
        let mut out = Vec::new();
        while let Some(d) = ds.pop_front() {
            match &d {
                NiceDeclaration::NiceDataSig(..) => self.add_data_type(st, d)?,
                NiceDeclaration::NiceDataDef(..) => {
                    let NiceDeclaration::NiceDataDef(_, b) = d else {
                        unreachable!()
                    };
                    let b = *b;
                    self.add_data_constructors(st, Some((b.name, b.params)), b.constructors)?;
                }
                NiceDeclaration::NiceLoneConstructor(..) => {
                    let NiceDeclaration::NiceLoneConstructor(_, cs) = d else {
                        unreachable!()
                    };
                    self.add_data_constructors(st, None, cs)?;
                }
                NiceDeclaration::FunSig(..) => self.add_fun_type(st, d)?,
                NiceDeclaration::FunDef(_, b) if !b.name.is_no_name() => self.add_fun_def(st, d)?,
                // It is a bit different for fun clauses because we may need to
                // grab a lot of clauses to handle ellipses properly.
                NiceDeclaration::NiceFunClause(..) => {
                    ds.push_front(d);
                    out.extend(self.add_fun_clauses(st, &mut ds)?);
                }
                // We do not need to worry about RecSig vs. RecDef: we know
                // there is exactly one of each for record definitions and
                // leaving them in place should be enough.
                _ => {
                    let i = st.current_decl_num;
                    st.current_decl_num = i + 1;
                    out.push((i, d));
                }
            }
        }
        Ok(out)
    }

    /// `isConstructor`: extract the name of the return type (if any) of a
    /// potential constructor.
    ///
    /// On failure, returns the name of the constructor and the list of
    /// candidates for the return type.
    fn is_constructor(&self, ns: &[Name], d: &NiceDeclaration) -> Result<Name, (Name, Vec<Name>)> {
        // A `constructor` block should only contain `NiceConstructor`s.
        let NiceDeclaration::Axiom(_, b) = d else {
            unreachable!("isConstructor on a non-axiom")
        };
        // Extract the return type and see it as an LHS-style pattern.  This may
        // fail, e.g. if the "return type" is a hole.
        let Some(e) = return_expr(&b.ty) else {
            return Err((b.name.clone(), Vec::new()));
        };
        let p = expr_to_pattern_with_holes(e.clone());
        let xs: Vec<Name> = ns
            .iter()
            .filter(|x| could_be_call_of(self.fixs.get(x), x, &p))
            .cloned()
            .collect();
        match <[Name; 1]>::try_from(xs.clone()) {
            Ok([x]) => Ok(x),
            Err(_) => Err((b.name.clone(), xs)),
        }
    }

    /// `interleavedDecl`: emit the bits attached to the given name that have
    /// been accumulated during processing of the interleaved mutual block.
    ///
    /// Warns about mistakes in parameters in data definition blocks; but those
    /// parameters are finally ignored, taking the parameters of the data
    /// signature instead.
    fn interleaved_decl(
        &mut self,
        k: Name,
        d: InterleavedDecl,
    ) -> NiceResult<Vec<(DeclNum, NiceDeclaration)>> {
        match d {
            InterleavedDecl::InterleavedData {
                num: i,
                sig,
                data_cons,
            } => {
                let NiceDeclaration::NiceDataSig(_, b) = &sig else {
                    unreachable!("InterleavedData without a data signature")
                };
                let (is_abstract, pc, uc) = (b.is_abstract, b.pos_check, b.uni_check);
                let fpars = parameters_to_def_parameters(b.params.clone());
                let r = k
                    .range()
                    .fuse(&fuse_ranges(fpars.iter().map(|p| p.thing.thing.range())));
                let Some((j, dds)) = data_cons else {
                    // Signature only.
                    return Ok(vec![(i, sig)]);
                };
                let mut all: Vec<NiceConstructor> = Vec::new();
                for (defpars, cs) in dds.into_vec().into_iter().rev() {
                    if !(defpars.is_empty() || defpars == fpars) {
                        let dr = fuse_ranges(defpars.iter().map(|p| p.thing.thing.range()));
                        self.n.declaration_warning(
                            DeclarationWarning_::InvalidDataOrRecDefParameter(
                                dr,
                                DataOrRecord_::IsData,
                                "parameter names".to_owned(),
                                "(in `interleaved mutual' blocks, parameters of a data definition must either be omitted or match exactly the parameters given in the data signature)".to_owned(),
                            ),
                        );
                    }
                    all.extend(cs);
                }
                let ddef_range = r.fuse(&fuse_ranges(all.iter().map(HasRange::range)));
                let ddef = NiceDeclaration::NiceDataDef(
                    ddef_range,
                    Box::new(NiceDataDef {
                        origin: Origin::UserWritten,
                        is_abstract,
                        pos_check: pc,
                        uni_check: uc,
                        name: k,
                        params: fpars,
                        constructors: all,
                    }),
                );
                Ok(vec![(i, sig), (j, ddef)])
            }

            InterleavedDecl::InterleavedFun {
                num: i,
                sig,
                fun_clauses,
            } => {
                let NiceDeclaration::FunSig(r, b) = &sig else {
                    unreachable!("InterleavedFun without a function signature")
                };
                let (r, is_abstract, instance, tc, cc, n) = (
                    r.clone(),
                    b.is_abstract,
                    b.instance.clone(),
                    b.term_check.clone(),
                    b.cov_check,
                    b.name.clone(),
                );
                let Some((j, dcs)) = fun_clauses else {
                    return Ok(vec![(i, sig)]);
                };
                let mut dss: Vec<Declaration> = Vec::new();
                let mut css: Vec<Clause> = Vec::new();
                for (ds, cs) in dcs.into_vec().into_iter().rev() {
                    dss.extend(ds.into_vec());
                    css.extend(cs.into_vec());
                }
                let fdef = NiceDeclaration::FunDef(
                    r,
                    Box::new(FunDef {
                        decls: List1::from_vec(dss).expect("non-empty"),
                        is_abstract,
                        instance,
                        term_check: tc,
                        cov_check: cc,
                        name: n,
                        clauses: List1::from_vec(css).expect("non-empty"),
                    }),
                );
                Ok(vec![(i, sig), (j, fdef)])
            }
        }
    }
}

/* ========================================================================== */
/* Old-style mutual blocks                                                    */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `mkOldMutual`: turn an old-style mutual block into a new-style mutual
    /// block by pushing the definitions to the end.
    ///
    /// Returns a `NiceMutual` unless the block is empty.
    fn mk_old_mutual(
        &mut self,
        kwr: KwRange,
        ds_: Vec<NiceDeclaration>,
    ) -> NiceResult<Option<NiceDeclaration>> {
        let r = kwr
            .range()
            .fuse(&fuse_ranges(ds_.iter().map(HasRange::range)));

        let sig_names: Vec<(Range, Name, DataRecOrFun)> = ds_
            .iter()
            .filter_map(|d| match decl_kind(d) {
                DeclKind::LoneSigDecl(r, k, x) => Some((r, x, k)),
                _ => None,
            })
            .collect();
        let def_names: Vec<(Name, DataRecOrFun)> = ds_
            .iter()
            .flat_map(|d| match decl_kind(d) {
                DeclKind::LoneDefs(k, xs) => {
                    xs.into_iter().map(|x| (x, k.clone())).collect::<Vec<_>>()
                }
                _ => Vec::new(),
            })
            .collect();
        // The set difference, with equality just on names.
        let lone_sig_names: Vec<(Range, Name, DataRecOrFun)> = sig_names
            .iter()
            .filter(|(_, x, _)| def_names.iter().all(|(y, _)| x != y))
            .map(|(r, x, k)| (r.clone(), x.clone(), k.clone()))
            .collect();
        let sig_name_set: BTreeSet<Name> = sig_names.iter().map(|(_, x, _)| x.clone()).collect();
        let lone_def_names: BTreeSet<Name> = def_names
            .iter()
            .filter(|(x, _)| !sig_name_set.contains(x))
            .map(|(x, _)| x.clone())
            .collect();

        // Turn the missing definitions into postulates.
        let ds = self
            .n
            .turn_lone_signatures_into_axioms(ds_, lone_sigs_from_lone_names(lone_sig_names));

        // Compute the termination, coverage and positivity checking flags for
        // the mutual block.  (Done before the partition below, which consumes
        // `ds`; upstream computes them afterwards, but they are pure.)
        let tc0 = self.n.state.term_chk.clone();
        let mut tcs = vec![tc0];
        tcs.extend(ds.iter().map(term_check));
        let cc0 = self.n.state.cov_chk;
        let mut ccs = vec![cc0];
        ccs.extend(ds.iter().map(cov_check));
        let pc0 = self.n.state.pos_chk;
        let mut pcs = vec![pc0];
        pcs.extend(ds.iter().map(positivity_check_old_mutual));

        // Sort the declarations in the mutual block.  Declarations of names go
        // to the top (this includes module definitions); definitions of names go
        // to the bottom.  Some declarations are forbidden, as their positioning
        // could confuse the user.
        let mut top: Vec<NiceDeclaration> = Vec::new();
        let mut bottom: Vec<NiceDeclaration> = Vec::new();
        for d in ds {
            match self.old_mutual_slot(&d, &lone_def_names)? {
                Slot::Top => top.push(d),
                Slot::Bottom => bottom.push(d),
                Slot::Invalid(s) => {
                    self.n
                        .declaration_warning(DeclarationWarning_::NotAllowedInMutual(
                            d.range(),
                            s.to_owned(),
                        ));
                }
            }
        }

        let tc = combine_termination_checks(&r, tcs)?;
        let cc = combine_coverage_checks(ccs);
        let pc = combine_positivity_checks(pcs);

        top.extend(bottom);
        Ok(List1::from_vec(top).map(|decls| {
            NiceDeclaration::NiceMutual(
                kwr,
                Box::new(NiceMutual {
                    term_check: tc,
                    cov_check: cc,
                    pos_check: pc,
                    decls,
                }),
            )
        }))
    }

    fn old_mutual_slot(
        &mut self,
        d: &NiceDeclaration,
        lone_def_names: &BTreeSet<Name>,
    ) -> NiceResult<Slot> {
        use NiceDeclaration as N;
        Ok(match d {
            // Andreas, 2013-11-23: allow postulates in mutual blocks.
            N::Axiom(..) => Slot::Top,
            N::NiceField(..) => Slot::Top,
            N::PrimitiveFunction(..) => Slot::Top,
            // Andreas, 2019-07-23, issue #3932: nested mutual blocks are not
            // supported.
            N::NiceMutual(..) => Slot::Invalid("mutual blocks"),
            // Andreas, 2018-10-29, issue #3246: we could allow modules (top),
            // but this is potentially confusing.
            N::NiceModule(..) => Slot::Invalid("Module definitions"),
            // Lone constructors are only allowed in new-style mutual blocks.
            N::NiceLoneConstructor(..) => Slot::Invalid("Lone constructors"),
            N::NiceModuleMacro(..) => Slot::Top,
            N::NiceOpen(..) => Slot::Top,
            N::NiceImport(..) => Slot::Top,
            N::NiceRecSig(..) => Slot::Top,
            N::NiceDataSig(..) => Slot::Top,
            // Andreas, 2017-10-09, issue #2576: keep `NiceFunClause` in, to
            // raise the error about a missing type signature in
            // ConcreteToAbstract rather than here.
            // Andreas, 2026-02-28, issue #4150: sort it up to give the
            // `MissingTypeSignature` error priority over potential `NotInScope`
            // errors.
            N::NiceFunClause(..) => Slot::Top,
            N::FunSig(..) => Slot::Top,
            N::FunDef(..) => Slot::Bottom,
            // Andreas, 2026-02-28, issue #4150: sort lone defs up to prioritise
            // the `MissingTypeSignature` error.
            N::NiceDataDef(_, b) => {
                if lone_def_names.contains(&b.name) {
                    Slot::Top
                } else {
                    Slot::Bottom
                }
            }
            N::NiceRecDef(_, b) => {
                if lone_def_names.contains(&b.name) {
                    Slot::Top
                } else {
                    Slot::Bottom
                }
            }
            // Andreas, 2018-05-11, issue #3051: allow pattern synonyms in mutual
            // blocks.  Andreas, 2018-10-29: we shift them to the bottom since
            // they might refer to constructors defined in a data type just above
            // them.
            N::NicePatternSyn(..) => Slot::Bottom,
            N::NiceGeneralize(..) => Slot::Top,
            N::NiceUnquoteDecl(..) => Slot::Top,
            N::NiceUnquoteDef(..) => Slot::Bottom,
            N::NiceUnquoteData(..) => Slot::Top,
            // Opaque blocks can not participate in old-style mutual recursion.
            // If some of the definitions are opaque then they all need to be.
            N::NiceOpaque(r, _) => {
                return self
                    .n
                    .declaration_exception(DeclarationException_::OpaqueInMutual(r.clone()));
            }
            N::NicePragma(_, p) => match &**p {
                // Error thrown in the type checker.
                Pragma::OptionsPragma(..) => Slot::Top,
                // Some builtins require a definition, and they affect type
                // checking.  Thus, we do not handle BUILTINs in mutual blocks
                // (at least for now).
                Pragma::BuiltinPragma(..) => Slot::Invalid("BUILTIN pragmas"),
                // The REWRITE pragma behaves differently before or after the
                // definition, and affects type checking.  Thus, we refuse it
                // here.
                Pragma::RewritePragma(..) => Slot::Invalid("REWRITE pragmas"),
                // Compiler pragmas are not needed for type checking, thus they
                // can go to the bottom.
                Pragma::ForeignPragma(..) => Slot::Bottom,
                Pragma::CompilePragma(..) => Slot::Bottom,
                Pragma::StaticPragma(..) => Slot::Bottom,
                Pragma::InlinePragma(..) => Slot::Bottom,
                Pragma::NotProjectionLikePragma(..) => Slot::Bottom,
                Pragma::OverlapPragma(..) => Slot::Top,
                // Error thrown in the scope checker.
                Pragma::ImpossiblePragma(..) => Slot::Top,
                // Does not matter, the pragma is removed.
                Pragma::EtaPragma(..) => Slot::Top,
                // Attaches to the record declaration that follows it.
                Pragma::EtaEqualityPragma(..) => Slot::Top,
                Pragma::WarningOnUsage(..) => Slot::Top,
                Pragma::WarningOnImport(..) => Slot::Top,
                // Only needs the name, not the definition.
                Pragma::InjectivePragma(..) => Slot::Top,
                Pragma::InjectiveForInferencePragma(..) => Slot::Top,
                // Only for printing.
                Pragma::DisplayPragma(..) => Slot::Top,
                // The attached pragmas have already been handled at this
                // point.  (FIXME(concrete::Pragma): `EtaEqualityPragma` belongs
                // in this list too, once the variant exists.)
                Pragma::CatchallPragma(..)
                | Pragma::TerminationCheckPragma(..)
                | Pragma::NoPositivityCheckPragma(..)
                | Pragma::PolarityPragma(..)
                | Pragma::NoUniverseCheckPragma(..)
                | Pragma::NoCoverageCheckPragma(..) => {
                    unreachable!("attached pragma survived into a mutual block")
                }
            },
        })
    }
}

/// Where a declaration goes in an old-style mutual block.
enum Slot {
    Top,
    Bottom,
    Invalid(&'static str),
}

/// `termCheck`.
///
/// Andreas, 2013-02-28 (issue #804): do not termination check a mutual block if
/// any of its inner declarations comes with a `{-# NO_TERMINATION_CHECK #-}`.
fn term_check(d: &NiceDeclaration) -> TerminationCheck {
    use NiceDeclaration as N;
    match d {
        N::FunSig(_, b) => b.term_check.clone(),
        N::FunDef(_, b) => b.term_check.clone(),
        N::NiceMutual(_, b) => b.term_check.clone(),
        N::NiceUnquoteDecl(_, b) => b.term_check.clone(),
        N::NiceUnquoteDef(_, b) => b.term_check.clone(),
        _ => TerminationCheck::TerminationCheck,
    }
}

/// `covCheck`.
fn cov_check(d: &NiceDeclaration) -> CoverageCheck {
    use NiceDeclaration as N;
    match d {
        N::FunSig(_, b) => b.cov_check,
        N::FunDef(_, b) => b.cov_check,
        N::NiceMutual(_, b) => b.cov_check,
        N::NiceUnquoteDecl(_, b) => b.cov_check,
        N::NiceUnquoteDef(_, b) => b.cov_check,
        _ => CoverageCheck::YesCoverageCheck,
    }
}

/// `positivityCheckOldMutual`.
///
/// ASR (26 December 2015): do not positivity check a mutual block if any of its
/// inner declarations comes with a `NO_POSITIVITY_CHECK` pragma.  See issue
/// #1614.
fn positivity_check_old_mutual(d: &NiceDeclaration) -> PositivityCheck {
    use NiceDeclaration as N;
    match d {
        N::NiceDataDef(_, b) => b.pos_check,
        N::NiceDataSig(_, b) => b.pos_check,
        N::NiceMutual(_, b) => b.pos_check,
        N::NiceRecSig(_, b) => b.pos_check,
        N::NiceRecDef(_, b) => b.pos_check,
        _ => PositivityCheck::YesPositivityCheck,
    }
}

/* ========================================================================== */
/* abstract / private / instance / macro blocks                               */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `abstractBlock`.
    ///
    /// Deviation: upstream returns the *unmodified* list when nothing was marked
    /// dirty, which persistent data structures make free; here the modified copy
    /// is built separately and thrown away in that case.
    fn abstract_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut ds_ = ds.clone();
        let any_change = self.mk_abstract_all(&r, &mut ds_)?;
        // Hack to avoid failing on inherited abstract blocks in where clauses.
        let inherited = r.null();
        if any_change {
            Ok(ds_)
        } else {
            if !inherited {
                self.n
                    .declaration_warning(DeclarationWarning_::UselessAbstract(r));
            }
            Ok(ds)
        }
    }

    /// `privateBlock`.
    fn private_block(
        &mut self,
        r: KwRange,
        o: Origin,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut ds_ = ds.clone();
        let any_change = self.mk_private_all(&r, o, &mut ds_)?;
        // Warn if a user-written `private` does not accomplish anything.
        if o == Origin::UserWritten {
            // Andreas, 2025-03-29: a user-written `private` is useless in
            // anonymous `where` modules, since Agda automatically inserts a
            // `private` there.
            let warn = if any_change {
                self.n.env.checking_where == crate::concrete::WhereClause_::AnyWhere_
            } else {
                true
            };
            if warn {
                self.n
                    .declaration_warning(DeclarationWarning_::UselessPrivate(r));
            }
        }
        Ok(if any_change { ds_ } else { ds })
    }

    /// `instanceBlock`.
    fn instance_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut ds_ = ds.clone();
        let any_change = ds_
            .iter_mut()
            .fold(false, |acc, d| mk_instance(&r, d) || acc);
        if any_change {
            Ok(ds_)
        } else {
            self.n
                .declaration_warning(DeclarationWarning_::UselessInstance(r));
            Ok(ds)
        }
    }

    /// `macroBlock`.
    fn macro_block(
        &mut self,
        r: KwRange,
        ds: Vec<NiceDeclaration>,
    ) -> NiceResult<Vec<NiceDeclaration>> {
        let mut ds_ = ds.clone();
        let mut any_change = false;
        for d in ds_.iter_mut() {
            any_change |= self.mk_macro(d)?;
        }
        if any_change {
            Ok(ds_)
        } else {
            self.n
                .declaration_warning(DeclarationWarning_::UselessMacro(r));
            Ok(ds)
        }
    }

    /// The `MakeMacro NiceDeclaration` instance.
    fn mk_macro(&mut self, d: &mut NiceDeclaration) -> NiceResult<bool> {
        match d {
            NiceDeclaration::FunSig(_, b) => {
                b.macro_ = IsMacro::MacroDef;
                Ok(true)
            }
            NiceDeclaration::FunDef(..) => Ok(false),
            d => self
                .n
                .declaration_exception(DeclarationException_::BadMacroDef(Box::new(d.clone()))),
        }
    }

    /// The `MakeAbstract [NiceDeclaration]` instance.
    fn mk_abstract_all(&mut self, kwr: &KwRange, ds: &mut [NiceDeclaration]) -> NiceResult<bool> {
        let mut dirty = false;
        for d in ds.iter_mut() {
            dirty |= self.mk_abstract(kwr, d)?;
        }
        Ok(dirty)
    }

    /// Make a declaration abstract.
    ///
    /// Returns whether there was a declaration that could be made abstract; if
    /// no abstraction is taking place, we want to complain about
    /// `UselessAbstract`.
    fn mk_abstract(&mut self, kwr: &KwRange, d: &mut NiceDeclaration) -> NiceResult<bool> {
        use NiceDeclaration as N;
        Ok(match d {
            N::NiceMutual(_, b) => {
                let mut dirty = false;
                for d in b.decls.iter_mut() {
                    dirty |= self.mk_abstract(kwr, d)?;
                }
                dirty
            }
            N::NiceLoneConstructor(_, ds) => self.mk_abstract_all(kwr, ds)?,
            N::FunDef(_, b) => {
                let dirty = set_abstract(&mut b.is_abstract);
                let mut dirty2 = false;
                for c in b.clauses.iter_mut() {
                    dirty2 |= mk_abstract_where(&mut c.where_clause);
                    dirty2 |= self.mk_abstract_clauses(kwr, &mut c.with_clauses)?;
                }
                dirty || dirty2
            }
            N::NiceDataDef(_, b) => {
                let dirty = set_abstract(&mut b.is_abstract);
                let dirty2 = self.mk_abstract_all(kwr, &mut b.constructors)?;
                dirty || dirty2
            }
            N::NiceRecDef(_, b) => set_abstract(&mut b.is_abstract),
            N::NiceFunClause(_, b) => set_abstract(&mut b.is_abstract),
            // The following declarations have an `IsAbstract` field but are not
            // really definitions, so we do not count them into the declarations
            // that can be made abstract (thus, do not notify progress).
            N::Axiom(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            N::FunSig(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            N::NiceRecSig(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            N::NiceDataSig(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            N::NiceField(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            N::PrimitiveFunction(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                false
            }
            // Andreas, 2016-07-17: it does have an effect on unquoted defs.
            // Need to set the updater state to dirty!
            N::NiceUnquoteDecl(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                true
            }
            N::NiceUnquoteDef(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                true
            }
            N::NiceUnquoteData(_, b) => {
                b.is_abstract = IsAbstract::AbstractDef;
                true
            }
            N::NiceModule(..) | N::NiceModuleMacro(..) | N::NicePragma(..) => false,
            N::NiceOpen(..) => {
                if !kwr.null() {
                    let r = d.range();
                    self.n
                        .declaration_warning(DeclarationWarning_::OpenImportAbstract(
                            r,
                            kwr.clone(),
                            OpenOrImport::OpenNotImport,
                        ));
                }
                false
            }
            N::NiceImport(..) => {
                if !kwr.null() {
                    let r = d.range();
                    self.n
                        .declaration_warning(DeclarationWarning_::OpenImportAbstract(
                            r,
                            kwr.clone(),
                            OpenOrImport::ImportMayOpen,
                        ));
                }
                false
            }
            N::NicePatternSyn(..) | N::NiceGeneralize(..) => false,
            N::NiceOpaque(_, b) => self.mk_abstract_all(kwr, &mut b.decls)?,
        })
    }

    fn mk_abstract_clauses(&mut self, kwr: &KwRange, cs: &mut [Clause]) -> NiceResult<bool> {
        let mut dirty = false;
        for c in cs.iter_mut() {
            dirty |= mk_abstract_where(&mut c.where_clause);
            dirty |= self.mk_abstract_clauses(kwr, &mut c.with_clauses)?;
        }
        Ok(dirty)
    }

    /// The `MakePrivate [NiceDeclaration]` instance.
    fn mk_private_all(
        &mut self,
        kwr: &KwRange,
        o: Origin,
        ds: &mut [NiceDeclaration],
    ) -> NiceResult<bool> {
        let mut dirty = false;
        for d in ds.iter_mut() {
            dirty |= self.mk_private(kwr, o, d)?;
        }
        Ok(dirty)
    }

    /// Make a declaration private.
    ///
    /// Andreas, 2012-11-17: returns whether there was a declaration that could
    /// be privatized.  If no privatization is taking place, we want to complain
    /// about `UselessPrivate`.
    fn mk_private(
        &mut self,
        kwr: &KwRange,
        o: Origin,
        d: &mut NiceDeclaration,
    ) -> NiceResult<bool> {
        use NiceDeclaration as N;
        Ok(match d {
            N::NiceMutual(_, b) => {
                let mut dirty = false;
                for d in b.decls.iter_mut() {
                    dirty |= self.mk_private(kwr, o, d)?;
                }
                dirty
            }
            N::NiceOpaque(_, b) => self.mk_private_all(kwr, o, &mut b.decls)?,
            N::NicePragma(..) => false,
            N::NiceOpen(_, b) => {
                if !kwr.null() {
                    if let Some(kwr_public) = b.directive.public_open.clone() {
                        let r = d.range();
                        self.n
                            .declaration_warning(DeclarationWarning_::OpenImportPrivate(
                                r,
                                kwr_public,
                                kwr.clone(),
                                OpenOrImport::OpenNotImport,
                            ));
                    }
                }
                false
            }
            N::NiceImport(b) => {
                if !kwr.null() {
                    if let Some(kwr_public) = b.directive.public_open.clone() {
                        let r = d.range();
                        self.n
                            .declaration_warning(DeclarationWarning_::OpenImportPrivate(
                                r,
                                kwr_public,
                                kwr.clone(),
                                OpenOrImport::ImportMayOpen,
                            ));
                    }
                }
                false
            }
            // Andreas, 2016-07-08, issue #2089: we need to propagate `private`
            // to the named where modules.
            N::FunDef(_, b) => {
                let mut dirty = false;
                for c in b.clauses.iter_mut() {
                    dirty |= mk_private_where(kwr, o, &mut c.where_clause);
                    dirty |= mk_private_clauses(kwr, o, &mut c.with_clauses);
                }
                dirty
            }
            // Issue #7998: constructors cannot be private.
            N::NiceLoneConstructor(..)
            | N::NiceDataDef(..)
            | N::NiceRecDef(..)
            | N::NiceUnquoteData(..) => false,
            d => match d.access_mut() {
                Some(p) => set_private(kwr, o, p),
                None => false,
            },
        })
    }
}

/// The `MakeAbstract IsAbstract` instance.
fn set_abstract(a: &mut IsAbstract) -> bool {
    match a {
        IsAbstract::AbstractDef => false,
        IsAbstract::ConcreteDef => {
            *a = IsAbstract::AbstractDef;
            true
        }
    }
}

/// The `MakePrivate Access` instance.
fn set_private(kwr: &KwRange, o: Origin, p: &mut Access) -> bool {
    match p {
        Access::PrivateAccess(..) => false,
        Access::PublicAccess => {
            *p = Access::PrivateAccess(kwr.clone(), o);
            true
        }
    }
}

/// The `MakeAbstract WhereClause` instance: the contents of a `where` clause are
/// abstract if the parent is.
///
/// These are inherited `abstract` blocks, indicated by an empty range for the
/// `abstract` keyword.
fn mk_abstract_where(wh: &mut WhereClause) -> bool {
    match wh {
        WhereClause::NoWhere => false,
        WhereClause::AnyWhere(_, ds) => {
            let ds = std::mem::take(ds);
            let inner = Declaration::Abstract(KwRange::empty(), ds);
            if let WhereClause::AnyWhere(_, slot) = wh {
                *slot = Box::new([inner]);
            }
            true
        }
        WhereClause::SomeWhere(_, b) => {
            let ds = std::mem::take(&mut b.decls);
            b.decls = Box::new([Declaration::Abstract(KwRange::empty(), ds)]);
            true
        }
    }
}

/// The `MakePrivate Clause` instance.
fn mk_private_clauses(kwr: &KwRange, o: Origin, cs: &mut [Clause]) -> bool {
    let mut dirty = false;
    for c in cs.iter_mut() {
        dirty |= mk_private_where(kwr, o, &mut c.where_clause);
        dirty |= mk_private_clauses(kwr, o, &mut c.with_clauses);
    }
    dirty
}

/// The `MakePrivate WhereClause` instance.
fn mk_private_where(kwr: &KwRange, o: Origin, wh: &mut WhereClause) -> bool {
    match wh {
        WhereClause::NoWhere => false,
        // `where`-declarations are protected behind an anonymous module, thus
        // they are effectively private by default.
        WhereClause::AnyWhere(..) => false,
        // Andreas, 2016-07-08: a named `where` module is private if the parent
        // function is private.  The contents of this module are not private,
        // unless declared so; thus, we do not recurse into the declarations.
        WhereClause::SomeWhere(_, b) => set_private(kwr, o, &mut b.access),
    }
}

/// Make a declaration eligible for instance search (`mkInstance`).
fn mk_instance(r0: &KwRange, d: &mut NiceDeclaration) -> bool {
    use NiceDeclaration as N;
    match d {
        N::NiceMutual(_, b) => b
            .decls
            .iter_mut()
            .fold(false, |acc, d| mk_instance(r0, d) || acc),
        N::NiceLoneConstructor(_, ds) => ds
            .iter_mut()
            .fold(false, |acc, d| mk_instance(r0, d) || acc),
        N::NiceOpaque(_, b) => b
            .decls
            .iter_mut()
            .fold(false, |acc, d| mk_instance(r0, d) || acc),
        N::NiceFunClause(..) => false,
        // Field instances are handled by the parser.
        N::NiceField(..) => false,
        d => match d.is_instance_mut() {
            Some(i) => set_instance(r0, i),
            None => false,
        },
    }
}

/// `setInstance`.
fn set_instance(r0: &KwRange, i: &mut IsInstance) -> bool {
    match i {
        IsInstance::InstanceDef(_) => false,
        IsInstance::NotInstanceDef => {
            *i = IsInstance::InstanceDef(r0.clone());
            true
        }
    }
}

/* ========================================================================== */
/* Parameters, tactics and rewrite attributes                                 */
/* ========================================================================== */

impl Nicifier<'_> {
    /// `niceDefParameters`: check data/record definition parameters for parts
    /// that are not allowed (allowed, if at all, in data/record signatures).
    fn nice_def_parameters(
        &mut self,
        data_or_rec: DataOrRecord_,
        ps: Parameters,
    ) -> NiceResult<DefParameters> {
        let mut out = Vec::new();
        for p in ps.into_vec() {
            match p {
                crate::concrete::LamBinding::DomainFree(x) => {
                    out.push(self.strip_def_parameter(data_or_rec, *x)?);
                }
                crate::concrete::LamBinding::DomainFull(t) => match *t {
                    crate::concrete::TypedBinding::TBind(_, b) => {
                        self.warn_def_parameter(data_or_rec, b.ty.range(), "parameter type");
                        for x in b.binders.into_vec() {
                            out.push(self.strip_def_parameter(data_or_rec, x)?);
                        }
                    }
                    crate::concrete::TypedBinding::TLet(r, _) => {
                        self.warn_def_parameter(data_or_rec, r, "parameter `let'");
                    }
                },
            }
        }
        Ok(out.into_boxed_slice())
    }

    fn warn_def_parameter(&mut self, data_or_rec: DataOrRecord_, r: Range, what: &str) {
        self.n
            .declaration_warning(DeclarationWarning_::InvalidDataOrRecDefParameter(
                r,
                data_or_rec,
                what.to_owned(),
                "(note: parameters may not repeat information from signature)".to_owned(),
            ));
    }

    fn strip_def_parameter(
        &mut self,
        data_or_rec: DataOrRecord_,
        x: crate::common::NamedArg<crate::concrete::Binder>,
    ) -> NiceResult<crate::common::WithHiding<crate::common::Named_<Name>>> {
        let info = x.info;
        let named = x.thing;
        let binder = named.thing;
        if !info.modality.null() {
            self.warn_def_parameter(data_or_rec, info.modality.range(), "parameter modality");
        }
        if !info.annotation.null() {
            let ar = info.annotation.range();
            self.warn_def_parameter(data_or_rec, ar, "parameter annotation");
        }
        if let Some(p) = &binder.pattern {
            self.warn_def_parameter(data_or_rec, p.range(), "pattern attached to parameter");
        }
        if !binder.name.tactic.is_empty() {
            let r = binder
                .name
                .tactic
                .the_tactic_attribute()
                .map_or(Range::None, HasRange::range);
            self.warn_def_parameter(data_or_rec, r, "tactic argument");
        }
        debug_assert!(
            binder.name.fixity == Fixity_::NONE,
            "fixity on a data/record definition parameter"
        );
        Ok(crate::common::WithHiding::new(
            info.hiding,
            crate::common::Named::new(named.name, binder.name.name),
        ))
    }

    /// `dropTactic`: make sure that the `TacticAttribute` is empty.
    fn drop_tactic(&mut self, tac: &TacticAttribute) {
        if let Some(re) = tac.the_tactic_attribute() {
            self.n
                .declaration_warning(DeclarationWarning_::InvalidTacticAttribute(re.range()));
        }
    }

    /// `dropRew`: ensure there is no local rewrite attribute.
    fn drop_rew<A: LensRewriteAnn>(&mut self, mut info: A) -> A {
        if is_rewrite(&info) {
            let r = info.get_rewrite_ann().range();
            self.n
                .declaration_warning(DeclarationWarning_::InvalidRewriteAttribute(r));
            info.set_rewrite_ann(RewriteAnn::IsNotRewrite);
        }
        info
    }
}

/* ========================================================================== */
/* Back to concrete declarations                                              */
/* ========================================================================== */

/// (Approximately) convert a [`NiceDeclaration`] back to a list of
/// [`Declaration`]s.
///
/// Only used for building `let`s and for printing error messages.
pub fn not_so_nice_declarations(d: NiceDeclaration) -> List1<Declaration> {
    use NiceDeclaration as N;
    fn inst(i: IsInstance, d: Declaration) -> List1<Declaration> {
        match i {
            IsInstance::InstanceDef(r) => {
                List1::singleton(Declaration::InstanceB(r, Box::new([d])))
            }
            IsInstance::NotInstanceDef => List1::singleton(d),
        }
    }
    fn flatten(ds: impl IntoIterator<Item = NiceDeclaration>) -> Vec<Declaration> {
        ds.into_iter()
            .flat_map(|d| not_so_nice_declarations(d).into_vec())
            .collect()
    }
    match d {
        N::Axiom(_, b) => inst(
            b.instance,
            Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
                info: b.info,
                tactic: TacticAttribute::default(),
                name: b.name,
                ty: b.ty,
            })),
        ),
        N::NiceField(_, b) => {
            List1::singleton(Declaration::FieldSig(Box::new(crate::concrete::FieldSig {
                instance: b.instance,
                tactic: b.tactic,
                name: b.name,
                ty: b.ty,
            })))
        }
        N::PrimitiveFunction(_, b) => List1::singleton(Declaration::Primitive(
            KwRange::empty(),
            Box::new([Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
                info: b.ty.info,
                tactic: TacticAttribute::default(),
                name: b.name,
                ty: b.ty.thing,
            }))]),
        )),
        N::NiceMutual(r, b) => List1::singleton(Declaration::Mutual(
            r,
            flatten(b.decls.into_vec()).into_boxed_slice(),
        )),
        N::NiceLoneConstructor(r, ds) => List1::singleton(Declaration::LoneConstructor(
            r,
            flatten(ds).into_boxed_slice(),
        )),
        N::NiceModule(r, b) => List1::singleton(Declaration::Module(
            r,
            Box::new(crate::concrete::ModuleDecl {
                erased: b.erased,
                name: b.name,
                telescope: b.telescope,
                decls: b.decls.into_boxed_slice(),
            }),
        )),
        N::NiceModuleMacro(r, b) => List1::singleton(Declaration::ModuleMacro(
            r,
            Box::new(crate::concrete::ModuleMacro {
                erased: b.erased,
                name: b.name,
                application: b.application,
                open: b.open,
                directive: b.directive,
            }),
        )),
        N::NiceOpen(kwr, b) => List1::singleton(Declaration::Open(
            kwr,
            Box::new(crate::concrete::Open {
                name: b.name,
                directive: b.directive,
            }),
        )),
        N::NiceImport(b) => {
            List1::singleton(Declaration::Import(Box::new(crate::concrete::Import {
                open: b.open,
                kw: b.kw,
                name: b.name,
                as_or_args: b.as_or_args,
                directive: b.directive,
            })))
        }
        N::NicePragma(_, p) => List1::singleton(Declaration::Pragma(p)),
        N::NiceRecSig(r, b) => List1::singleton(Declaration::RecordSig(
            r,
            Box::new(crate::concrete::RecordSig {
                erased: b.erased,
                name: b.name,
                params: b.params,
                ty: b.ty,
            }),
        )),
        N::NiceDataSig(r, b) => List1::singleton(Declaration::DataSig(
            r,
            Box::new(crate::concrete::DataSig {
                erased: b.erased,
                name: b.name,
                params: b.params,
                ty: b.ty,
            }),
        )),
        N::NiceFunClause(_, b) => List1::singleton(b.decl),
        N::FunSig(_, b) => inst(
            b.instance,
            Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
                info: b.info,
                tactic: TacticAttribute::default(),
                name: b.name,
                ty: b.ty,
            })),
        ),
        N::FunDef(_, b) => b.decls,
        N::NiceDataDef(r, b) => List1::singleton(Declaration::DataDef(
            r,
            Box::new(crate::concrete::DataDef {
                name: b.name,
                params: def_parameters_to_parameters(b.params),
                constructors: flatten(b.constructors).into_boxed_slice(),
            }),
        )),
        N::NiceRecDef(r, b) => List1::singleton(Declaration::RecordDef(
            r,
            Box::new(crate::concrete::RecordDef {
                name: b.name,
                directives: b.directives.into_boxed_slice(),
                params: def_parameters_to_parameters(b.params),
                decls: b.decls.into_boxed_slice(),
            }),
        )),
        N::NicePatternSyn(r, b) => List1::singleton(Declaration::PatternSyn(
            r,
            Box::new(crate::concrete::PatternSyn {
                name: b.name,
                args: b.args.into_boxed_slice(),
                pattern: b.pattern,
            }),
        )),
        N::NiceGeneralize(_, b) => List1::singleton(Declaration::Generalize(
            KwRange::empty(),
            Box::new([Declaration::TypeSig(Box::new(crate::concrete::TypeSig {
                info: b.info,
                tactic: b.tactic,
                name: b.name,
                ty: b.ty,
            }))]),
        )),
        N::NiceUnquoteDecl(r, b) => inst(
            b.instance,
            Declaration::UnquoteDecl(
                r,
                Box::new(crate::concrete::Unquote {
                    names: b.names.into_boxed_slice(),
                    expr: b.expr,
                }),
            ),
        ),
        N::NiceUnquoteDef(r, b) => List1::singleton(Declaration::UnquoteDef(
            r,
            Box::new(crate::concrete::Unquote {
                names: b.names.into_boxed_slice(),
                expr: b.expr,
            }),
        )),
        N::NiceUnquoteData(r, b) => List1::singleton(Declaration::UnquoteData(
            r,
            Box::new(crate::concrete::UnquoteData {
                name: b.name,
                constructors: b.constructors.into_boxed_slice(),
                expr: b.expr,
            }),
        )),
        N::NiceOpaque(r, b) => {
            let mut ds = vec![Declaration::Unfolding(
                r.clone(),
                b.unfolding.into_boxed_slice(),
            )];
            ds.extend(flatten(b.decls));
            List1::singleton(Declaration::Opaque(r, ds.into_boxed_slice()))
        }
    }
}

/// `niceHasAbstract`.
pub fn nice_has_abstract(d: &NiceDeclaration) -> Option<IsAbstract> {
    d.nice_has_abstract()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{default_arg, default_arg_info};
    use crate::concrete::name::simple_name;
    use crate::concrete::{FunClause, TypeSig, LHS, RHS};

    /* ---------------------------------------------------------------- */
    /* Building concrete declarations                                    */
    /* ---------------------------------------------------------------- */

    fn u() -> Expr {
        Expr::Underscore(Range::None, None)
    }

    fn kw() -> KwRange {
        KwRange::empty()
    }

    /// A non-empty keyword range.
    ///
    /// `abstract_block` treats an empty one as an *inherited* `abstract` (the
    /// nicifier inserts those itself when abstracting a `where` block) and
    /// suppresses `UselessAbstract` for it, so tests about that warning need a
    /// range the user could have written.
    fn kw_at() -> KwRange {
        use crate::position::{Interval, Position, SrcFile};
        crate::common::kw_range(&Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(9, 1, 9)),
        ))
    }

    /// `x : _`
    fn type_sig(x: &str) -> Declaration {
        Declaration::TypeSig(Box::new(TypeSig {
            info: default_arg_info(),
            tactic: TacticAttribute::default(),
            name: simple_name(x),
            ty: u(),
        }))
    }

    /// `x = _`
    fn clause(x: &str) -> Declaration {
        clause_with(x, Vec::new())
    }

    /// `x | w1 | .. = _`
    fn clause_with(x: &str, with_expr: Vec<crate::concrete::WithExpr>) -> Declaration {
        Declaration::FunClause(Box::new(FunClause {
            info: default_arg_info(),
            lhs: LHS {
                original_pattern: Pattern::IdentP(true, Box::new(QName::QName(simple_name(x)))),
                rewrite_eqn: Box::new([]),
                with_expr: with_expr.into_boxed_slice(),
            },
            rhs: RHS::RHS(u()),
            where_clause: WhereClause::NoWhere,
            catchall: Catchall::NoCatchall,
        }))
    }

    fn data_sig(x: &str) -> Declaration {
        Declaration::DataSig(
            Range::None,
            Box::new(crate::concrete::DataSig {
                erased: default_erased(),
                name: simple_name(x),
                params: Box::new([]),
                ty: u(),
            }),
        )
    }

    fn data_def(x: &str, cs: Vec<Declaration>) -> Declaration {
        Declaration::DataDef(
            Range::None,
            Box::new(crate::concrete::DataDef {
                name: simple_name(x),
                params: Box::new([]),
                constructors: cs.into_boxed_slice(),
            }),
        )
    }

    fn record(x: &str, dirs: Vec<RecordDirective>) -> Declaration {
        Declaration::Record(
            Range::None,
            Box::new(crate::concrete::Record {
                erased: default_erased(),
                name: simple_name(x),
                directives: dirs.into_boxed_slice(),
                params: Box::new([]),
                ty: u(),
                decls: Box::new([]),
            }),
        )
    }

    fn record_def(x: &str) -> Declaration {
        Declaration::RecordDef(
            Range::None,
            Box::new(crate::concrete::RecordDef {
                name: simple_name(x),
                directives: Box::new([]),
                params: Box::new([]),
                decls: Box::new([]),
            }),
        )
    }

    /* ---------------------------------------------------------------- */
    /* Running the nicifier                                              */
    /* ---------------------------------------------------------------- */

    fn nicify(ds: Vec<Declaration>) -> (NiceResult<Vec<NiceDeclaration>>, NiceWarnings) {
        let fixs = Fixities::new();
        run_nice(NiceEnv::default(), |n| n.nice_declarations(&fixs, ds))
    }

    fn ok(ds: Vec<Declaration>) -> Vec<NiceDeclaration> {
        let (r, ws) = nicify(ds);
        assert!(
            ws.is_empty(),
            "unexpected warnings: {:?}",
            ws.iter().map(|w| w.name()).collect::<Vec<_>>()
        );
        r.expect("nicifier failed")
    }

    fn warns(ds: Vec<Declaration>) -> Vec<&'static str> {
        let (r, ws) = nicify(ds);
        assert!(r.is_ok(), "nicifier failed: {}", r.unwrap_err());
        ws.iter().map(|w| w.name()).collect()
    }

    fn fails(ds: Vec<Declaration>) -> &'static str {
        let (r, _) = nicify(ds);
        r.expect_err("expected the nicifier to fail")
            .exception
            .name()
    }

    /* ---------------------------------------------------------------- */
    /* Signatures and definitions                                        */
    /* ---------------------------------------------------------------- */

    #[test]
    fn a_signature_with_no_definition_becomes_an_axiom_with_a_warning() {
        let (r, ws) = nicify(vec![type_sig("f")]);
        let ds = r.unwrap();
        assert!(
            matches!(ds.as_slice(), [NiceDeclaration::Axiom(..)]),
            "got {ds:?}"
        );
        assert_eq!(
            ws.iter().map(|w| w.name()).collect::<Vec<_>>(),
            ["MissingDefinitions"]
        );
    }

    #[test]
    fn a_definition_with_no_signature_gets_an_underscore_signature() {
        // `f = _` alone: `mkFunDef` invents `f : _`, and the inferred mutual
        // block then closes immediately because the definition follows.
        let ds = ok(vec![clause("f")]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a single mutual block, got {ds:?}")
        };
        assert!(matches!(
            m.decls.as_slice(),
            [NiceDeclaration::FunSig(..), NiceDeclaration::FunDef(..)]
        ));
    }

    #[test]
    fn a_signature_and_its_clause_form_an_inferred_mutual_block() {
        let ds = ok(vec![type_sig("f"), clause("f")]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a single mutual block, got {ds:?}")
        };
        assert_eq!(m.decls.len(), 2);
        assert!(matches!(m.decls[0], NiceDeclaration::FunSig(..)));
        let NiceDeclaration::FunDef(_, d) = &m.decls[1] else {
            panic!("expected a function definition")
        };
        assert_eq!(d.name, simple_name("f"));
        assert_eq!(d.clauses.len(), 1);
    }

    #[test]
    fn two_signatures_and_two_definitions_form_one_mutual_block() {
        // The block opened by `f`'s signature stays open until `g`, declared in
        // between, is defined too.
        let ds = ok(vec![type_sig("f"), type_sig("g"), clause("f"), clause("g")]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a single mutual block, got {ds:?}")
        };
        assert_eq!(m.decls.len(), 4);
    }

    #[test]
    fn separate_definitions_form_separate_mutual_blocks() {
        let ds = ok(vec![type_sig("f"), clause("f"), type_sig("g"), clause("g")]);
        assert_eq!(ds.len(), 2);
        assert!(ds
            .iter()
            .all(|d| matches!(d, NiceDeclaration::NiceMutual(..))));
    }

    #[test]
    fn a_duplicated_signature_is_a_duplicate_definition() {
        assert_eq!(
            fails(vec![type_sig("f"), type_sig("f")]),
            "DuplicateDefinition"
        );
    }

    #[test]
    fn defining_a_data_signature_as_a_record_is_a_wrong_definition() {
        assert_eq!(
            fails(vec![data_sig("T"), record_def("T")]),
            "WrongDefinition"
        );
    }

    /* ---------------------------------------------------------------- */
    /* Old-style mutual blocks                                           */
    /* ---------------------------------------------------------------- */

    #[test]
    fn an_old_style_mutual_block_sorts_definitions_to_the_bottom() {
        let ds = ok(vec![Declaration::Mutual(
            kw(),
            Box::new([type_sig("f"), clause("f"), type_sig("g"), clause("g")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let kinds: Vec<&str> = m
            .decls
            .iter()
            .map(|d| match d {
                NiceDeclaration::FunSig(..) => "sig",
                NiceDeclaration::FunDef(..) => "def",
                _ => "other",
            })
            .collect();
        assert_eq!(kinds, ["sig", "sig", "def", "def"]);
    }

    #[test]
    fn a_nested_mutual_block_is_not_allowed_in_a_mutual_block() {
        let ws = warns(vec![Declaration::Mutual(
            kw(),
            Box::new([Declaration::Mutual(
                kw(),
                Box::new([type_sig("f"), clause("f")]),
            )]),
        )]);
        assert!(ws.contains(&"NotAllowedInMutual"), "{ws:?}");
    }

    #[test]
    fn an_opaque_block_cannot_be_in_a_mutual_block() {
        assert_eq!(
            fails(vec![Declaration::Mutual(
                kw(),
                Box::new([Declaration::Opaque(
                    kw(),
                    Box::new([type_sig("f"), clause("f")])
                )]),
            )]),
            "OpaqueInMutual"
        );
    }

    #[test]
    fn a_mutual_block_breaks_a_pending_implicit_one() {
        assert_eq!(
            fails(vec![
                type_sig("f"),
                Declaration::Mutual(kw(), Box::new([type_sig("g"), clause("g")])),
            ]),
            "DisallowedInterleavedMutual"
        );
    }

    #[test]
    fn an_empty_mutual_block_warns() {
        assert_eq!(
            warns(vec![Declaration::Mutual(kw(), Box::new([]))]),
            ["EmptyMutual"]
        );
    }

    /* ---------------------------------------------------------------- */
    /* abstract / private / instance / macro                             */
    /* ---------------------------------------------------------------- */

    #[test]
    fn an_abstract_block_marks_the_definition_abstract() {
        let ds = ok(vec![Declaration::Abstract(
            kw(),
            Box::new([type_sig("f"), clause("f")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        // The signature is marked abstract without counting as progress; the
        // definition is what makes the block useful.
        let NiceDeclaration::FunDef(_, d) = &m.decls[1] else {
            panic!("expected a definition")
        };
        assert_eq!(d.is_abstract, IsAbstract::AbstractDef);
    }

    #[test]
    fn an_abstract_block_with_nothing_to_abstract_warns() {
        let ws = warns(vec![Declaration::Abstract(
            kw_at(),
            Box::new([Declaration::Open(
                kw(),
                Box::new(crate::concrete::Open {
                    name: QName::QName(simple_name("M")),
                    directive: crate::common::default_import_dir(),
                }),
            )]),
        )]);
        // `abstract` over an `open` also warns that it has no effect there.
        assert_eq!(ws, ["OpenImportAbstract", "UselessAbstract"]);
    }

    #[test]
    fn an_empty_abstract_block_warns() {
        assert_eq!(
            warns(vec![Declaration::Abstract(kw(), Box::new([]))]),
            ["EmptyAbstract"]
        );
    }

    #[test]
    fn a_private_block_marks_the_signature_private() {
        let ds = ok(vec![Declaration::Private(
            kw(),
            Origin::UserWritten,
            Box::new([type_sig("f"), clause("f")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunSig(_, s) = &m.decls[0] else {
            panic!("expected a signature")
        };
        assert!(matches!(s.access, Access::PrivateAccess(..)));
    }

    #[test]
    fn nested_private_inside_abstract_marks_both() {
        let ds = ok(vec![Declaration::Abstract(
            kw(),
            Box::new([Declaration::Private(
                kw(),
                Origin::UserWritten,
                Box::new([type_sig("f"), clause("f")]),
            )]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunSig(_, s) = &m.decls[0] else {
            panic!("expected a signature")
        };
        assert!(matches!(s.access, Access::PrivateAccess(..)));
        assert_eq!(s.is_abstract, IsAbstract::AbstractDef);
        let NiceDeclaration::FunDef(_, d) = &m.decls[1] else {
            panic!("expected a definition")
        };
        assert_eq!(d.is_abstract, IsAbstract::AbstractDef);
    }

    #[test]
    fn a_private_block_with_nothing_to_privatise_warns() {
        let ws = warns(vec![Declaration::Private(
            kw(),
            Origin::UserWritten,
            Box::new([Declaration::Open(
                kw(),
                Box::new(crate::concrete::Open {
                    name: QName::QName(simple_name("M")),
                    directive: crate::common::default_import_dir(),
                }),
            )]),
        )]);
        assert_eq!(ws, ["UselessPrivate"]);
    }

    #[test]
    fn an_empty_private_block_warns() {
        assert_eq!(
            warns(vec![Declaration::Private(
                kw(),
                Origin::UserWritten,
                Box::new([])
            )]),
            ["EmptyPrivate"]
        );
    }

    #[test]
    fn an_instance_block_marks_the_signature_an_instance() {
        let ds = ok(vec![Declaration::InstanceB(
            kw(),
            Box::new([type_sig("f"), clause("f")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunSig(_, s) = &m.decls[0] else {
            panic!("expected a signature")
        };
        assert!(matches!(s.instance, IsInstance::InstanceDef(_)));
    }

    #[test]
    fn an_empty_instance_or_macro_block_warns() {
        assert_eq!(
            warns(vec![Declaration::InstanceB(kw(), Box::new([]))]),
            ["EmptyInstance"]
        );
        assert_eq!(
            warns(vec![Declaration::Macro(kw(), Box::new([]))]),
            ["EmptyMacro"]
        );
    }

    #[test]
    fn a_macro_block_marks_the_signature_a_macro() {
        let ds = ok(vec![Declaration::Macro(
            kw(),
            Box::new([type_sig("f"), clause("f")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunSig(_, s) = &m.decls[0] else {
            panic!("expected a signature")
        };
        assert_eq!(s.macro_, IsMacro::MacroDef);
    }

    #[test]
    fn a_postulate_in_a_macro_block_is_a_bad_macro_definition() {
        assert_eq!(
            fails(vec![Declaration::Macro(
                kw(),
                Box::new([Declaration::Postulate(kw(), Box::new([type_sig("f")]))]),
            )]),
            "BadMacroDef"
        );
    }

    /* ---------------------------------------------------------------- */
    /* postulate / primitive / field blocks                              */
    /* ---------------------------------------------------------------- */

    #[test]
    fn a_postulate_block_yields_axioms() {
        let ds = ok(vec![Declaration::Postulate(
            kw(),
            Box::new([type_sig("A"), type_sig("B")]),
        )]);
        assert_eq!(ds.len(), 2);
        assert!(ds.iter().all(|d| matches!(d, NiceDeclaration::Axiom(..))));
    }

    #[test]
    fn a_data_definition_in_a_postulate_block_is_the_wrong_content() {
        assert_eq!(
            fails(vec![Declaration::Postulate(
                kw(),
                Box::new([data_def("D", vec![])]),
            )]),
            "WrongContentBlock"
        );
    }

    #[test]
    fn empty_blocks_warn() {
        assert_eq!(
            warns(vec![Declaration::Postulate(kw(), Box::new([]))]),
            ["EmptyPostulate"]
        );
        assert_eq!(
            warns(vec![Declaration::Primitive(kw(), Box::new([]))]),
            ["EmptyPrimitive"]
        );
        assert_eq!(
            warns(vec![Declaration::Field(kw(), Box::new([]))]),
            ["EmptyField"]
        );
        assert_eq!(
            warns(vec![Declaration::Generalize(kw(), Box::new([]))]),
            ["EmptyGeneralize"]
        );
        assert_eq!(
            warns(vec![Declaration::LoneConstructor(kw(), Box::new([]))]),
            ["EmptyConstructor"]
        );
    }

    #[test]
    fn a_primitive_block_yields_primitive_functions() {
        let ds = ok(vec![Declaration::Primitive(
            kw(),
            Box::new([type_sig("p")]),
        )]);
        assert!(matches!(
            ds.as_slice(),
            [NiceDeclaration::PrimitiveFunction(..)]
        ));
    }

    #[test]
    fn an_instance_primitive_warns_that_instance_is_useless() {
        let ws = warns(vec![Declaration::Primitive(
            kw(),
            Box::new([Declaration::InstanceB(kw(), Box::new([type_sig("p")]))]),
        )]);
        assert_eq!(ws, ["UselessInstance"]);
    }

    /* ---------------------------------------------------------------- */
    /* Data and record declarations                                      */
    /* ---------------------------------------------------------------- */

    #[test]
    fn a_data_declaration_splits_into_a_signature_and_a_definition() {
        let ds = ok(vec![Declaration::Data(
            Range::None,
            Box::new(crate::concrete::Data {
                erased: default_erased(),
                name: simple_name("D"),
                params: Box::new([]),
                ty: u(),
                constructors: Box::new([type_sig("c")]),
            }),
        )]);
        // The signature opens an inferred mutual block that the definition
        // immediately closes.
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        assert!(matches!(m.decls[0], NiceDeclaration::NiceDataSig(..)));
        let NiceDeclaration::NiceDataDef(_, d) = &m.decls[1] else {
            panic!("expected a data definition")
        };
        assert_eq!(d.constructors.len(), 1);
        // The user wrote one declaration that we split, so the origin is
        // `Inserted`.
        assert_eq!(d.origin, Origin::Inserted);
    }

    #[test]
    fn a_record_without_a_constructor_is_accepted() {
        let ds = ok(vec![record("R", vec![])]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        assert!(matches!(m.decls[0], NiceDeclaration::NiceRecSig(..)));
        let NiceDeclaration::NiceRecDef(_, d) = &m.decls[1] else {
            panic!("expected a record definition")
        };
        assert!(d.directives.is_empty());
    }

    #[test]
    fn a_record_with_a_constructor_keeps_the_directive() {
        let ds = ok(vec![record(
            "R",
            vec![RecordDirective::Constructor(
                simple_name("mkR"),
                IsInstance::NotInstanceDef,
            )],
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::NiceRecDef(_, d) = &m.decls[1] else {
            panic!("expected a record definition")
        };
        assert!(matches!(
            d.directives.as_slice(),
            [RecordDirective::Constructor(..)]
        ));
    }

    #[test]
    fn a_lone_constructor_block_outside_interleaved_mutual_is_kept() {
        // `NiceLoneConstructor` is only *rejected* later, by the scope checker;
        // the nicifier just wraps it.
        let ds = ok(vec![Declaration::LoneConstructor(
            kw(),
            Box::new([type_sig("c")]),
        )]);
        assert!(matches!(
            ds.as_slice(),
            [NiceDeclaration::NiceLoneConstructor(..)]
        ));
    }

    /* ---------------------------------------------------------------- */
    /* Interleaved mutual blocks                                         */
    /* ---------------------------------------------------------------- */

    #[test]
    fn an_interleaved_mutual_block_regroups_signatures_and_definitions() {
        let ds = ok(vec![Declaration::InterleavedMutual(
            kw(),
            Box::new([
                data_sig("D"),
                type_sig("f"),
                data_def("D", vec![]),
                clause("f"),
            ]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let kinds: Vec<&str> = m
            .decls
            .iter()
            .map(|d| match d {
                NiceDeclaration::NiceDataSig(..) => "datasig",
                NiceDeclaration::NiceDataDef(..) => "datadef",
                NiceDeclaration::FunSig(..) => "funsig",
                NiceDeclaration::FunDef(..) => "fundef",
                _ => "other",
            })
            .collect();
        assert_eq!(kinds, ["datasig", "funsig", "datadef", "fundef"]);
    }

    #[test]
    fn a_data_definition_without_a_signature_warns_inside_interleaved_mutual() {
        let ws = warns(vec![Declaration::InterleavedMutual(
            kw(),
            Box::new([data_def("D", vec![])]),
        )]);
        assert!(ws.contains(&"MissingDataDeclaration"), "{ws:?}");
    }

    /* ---------------------------------------------------------------- */
    /* opaque / unfolding                                                */
    /* ---------------------------------------------------------------- */

    #[test]
    fn an_unfolding_outside_an_opaque_block_is_an_error() {
        assert_eq!(
            fails(vec![Declaration::Unfolding(kw(), Box::new([]))]),
            "UnfoldingOutsideOpaque"
        );
    }

    #[test]
    fn an_opaque_block_collects_its_leading_unfoldings() {
        let ds = ok(vec![Declaration::Opaque(
            kw(),
            Box::new([
                Declaration::Unfolding(kw(), Box::new([QName::QName(simple_name("g"))])),
                type_sig("f"),
                clause("f"),
            ]),
        )]);
        let [NiceDeclaration::NiceOpaque(_, b)] = ds.as_slice() else {
            panic!("expected an opaque block, got {ds:?}")
        };
        assert_eq!(b.unfolding.len(), 1);
        assert!(matches!(
            b.decls.as_slice(),
            [NiceDeclaration::NiceMutual(..)]
        ));
    }

    /* ---------------------------------------------------------------- */
    /* unquote                                                           */
    /* ---------------------------------------------------------------- */

    #[test]
    fn unquote_def_without_a_signature_is_an_error() {
        assert_eq!(
            fails(vec![Declaration::UnquoteDef(
                Range::None,
                Box::new(crate::concrete::Unquote {
                    names: Box::new([simple_name("f")]),
                    expr: u(),
                }),
            )]),
            "UnquoteDefRequiresSignature"
        );
    }

    #[test]
    fn unquote_def_with_a_signature_is_accepted() {
        let ds = ok(vec![
            type_sig("f"),
            Declaration::UnquoteDef(
                Range::None,
                Box::new(crate::concrete::Unquote {
                    names: Box::new([simple_name("f")]),
                    expr: u(),
                }),
            ),
        ]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        assert!(matches!(m.decls[1], NiceDeclaration::NiceUnquoteDef(..)));
    }

    /* ---------------------------------------------------------------- */
    /* Pragmas                                                           */
    /* ---------------------------------------------------------------- */

    #[test]
    fn a_catchall_pragma_not_before_a_clause_warns() {
        let ws = warns(vec![Declaration::Pragma(Box::new(Pragma::CatchallPragma(
            Range::None,
        )))]);
        assert_eq!(ws, ["InvalidCatchallPragma"]);
    }

    #[test]
    fn a_catchall_pragma_between_clauses_is_attached_to_the_next_one() {
        // The pragma is picked up by `could_be_fun_clause_of`, so it travels
        // with the run of clauses and `mk_clauses` attaches it.
        let ds = ok(vec![
            type_sig("f"),
            clause("f"),
            Declaration::Pragma(Box::new(Pragma::CatchallPragma(Range::None))),
            clause("f"),
        ]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunDef(_, d) = &m.decls[1] else {
            panic!("expected a definition")
        };
        assert_eq!(d.clauses.len(), 2);
        assert!(matches!(d.clauses[0].catchall, Catchall::NoCatchall));
        assert!(matches!(d.clauses[1].catchall, Catchall::YesCatchall(_)));
    }

    #[test]
    fn a_catchall_pragma_before_the_first_clause_of_a_declared_function_is_dropped() {
        // Faithful to upstream: `nicePragma` puts it in the state, the
        // `FunClause` branch of `nice1` pops it, and the branch that matches the
        // clauses to a type signature calls `mkClauses1 ... empty`, so it is
        // used only for a clause *without* a signature (`NiceFunClause`).
        let ds = ok(vec![
            type_sig("f"),
            Declaration::Pragma(Box::new(Pragma::CatchallPragma(Range::None))),
            clause("f"),
        ]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        let NiceDeclaration::FunDef(_, d) = &m.decls[1] else {
            panic!("expected a definition")
        };
        assert!(matches!(d.clauses.head().catchall, Catchall::NoCatchall));
    }

    #[test]
    fn a_termination_pragma_not_before_a_function_warns() {
        let ws = warns(vec![
            Declaration::Pragma(Box::new(Pragma::TerminationCheckPragma(
                Range::None,
                Box::new(TerminationCheck::Terminating),
            ))),
            Declaration::Postulate(kw(), Box::new([type_sig("A")])),
        ]);
        assert_eq!(ws, ["InvalidTerminationCheckPragma"]);
    }

    #[test]
    fn the_removed_no_termination_check_pragma_warns_and_becomes_non_terminating() {
        let ws = warns(vec![
            Declaration::Pragma(Box::new(Pragma::TerminationCheckPragma(
                Range::None,
                Box::new(TerminationCheck::NoTerminationCheck),
            ))),
            type_sig("f"),
            clause("f"),
        ]);
        assert_eq!(ws, ["PragmaNoTerminationCheck"]);
    }

    #[test]
    fn a_positivity_pragma_not_before_a_data_type_warns() {
        let ws = warns(vec![
            Declaration::Pragma(Box::new(Pragma::NoPositivityCheckPragma(Range::None))),
            Declaration::Postulate(kw(), Box::new([type_sig("A")])),
        ]);
        assert_eq!(ws, ["InvalidNoPositivityCheckPragma"]);
    }

    #[test]
    fn a_positivity_pragma_before_a_data_type_is_attached() {
        let ds = ok(vec![
            Declaration::Pragma(Box::new(Pragma::NoPositivityCheckPragma(Range::None))),
            Declaration::Data(
                Range::None,
                Box::new(crate::concrete::Data {
                    erased: default_erased(),
                    name: simple_name("D"),
                    params: Box::new([]),
                    ty: u(),
                    constructors: Box::new([]),
                }),
            ),
        ]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block, got {ds:?}")
        };
        assert_eq!(m.pos_check, PositivityCheck::NoPositivityCheck);
        let NiceDeclaration::NiceDataDef(_, d) = &m.decls[1] else {
            panic!("expected a data definition")
        };
        assert_eq!(d.pos_check, PositivityCheck::NoPositivityCheck);
    }

    #[test]
    fn an_unsafe_pragma_warns_in_a_safe_module() {
        let fixs = Fixities::new();
        let env = NiceEnv {
            safe_but_not_builtin: true,
            ..NiceEnv::default()
        };
        let ds = vec![
            Declaration::Pragma(Box::new(Pragma::TerminationCheckPragma(
                Range::None,
                Box::new(TerminationCheck::NonTerminating),
            ))),
            type_sig("f"),
            clause("f"),
        ];
        let (r, ws) = run_nice(env, |n| n.nice_declarations(&fixs, ds));
        assert!(r.is_ok());
        assert!(
            ws.iter()
                .any(|w| w.name() == "SafeFlagNonTerminating" && w.is_unsafe()),
            "{:?}",
            ws.iter().map(|w| w.name()).collect::<Vec<_>>()
        );
    }

    /* ---------------------------------------------------------------- */
    /* Termination check combination                                     */
    /* ---------------------------------------------------------------- */

    #[test]
    fn combining_compatible_termination_checks() {
        use crate::common::TerminationCheck as T;
        let go = |tcs: Vec<TerminationCheck>| combine_termination_checks(&Range::None, tcs);
        assert!(matches!(go(vec![]).unwrap(), T::TerminationCheck));
        assert!(matches!(
            go(vec![T::TerminationCheck, T::Terminating]).unwrap(),
            T::Terminating
        ));
        assert!(matches!(
            go(vec![T::NoTerminationCheck, T::Terminating]).unwrap(),
            T::Terminating
        ));
        assert!(matches!(
            go(vec![T::NonTerminating, T::NonTerminating]).unwrap(),
            T::NonTerminating
        ));
    }

    #[test]
    fn combining_incompatible_termination_checks_is_an_invalid_measure_mutual() {
        use crate::common::TerminationCheck as T;
        let go = |tcs: Vec<TerminationCheck>| {
            combine_termination_checks(&Range::None, tcs)
                .unwrap_err()
                .exception
                .name()
        };
        assert_eq!(
            go(vec![T::Terminating, T::NonTerminating]),
            "InvalidMeasureMutual"
        );
        assert_eq!(
            go(vec![T::NonTerminating, T::NoTerminationCheck]),
            "InvalidMeasureMutual"
        );
        assert_eq!(
            go(vec![
                T::TerminationMeasure(Range::None, simple_name("x")),
                T::Terminating
            ]),
            "InvalidMeasureMutual"
        );
    }

    #[test]
    fn a_mutual_block_with_clashing_termination_pragmas_fails() {
        let (r, _) = nicify(vec![Declaration::Mutual(
            kw(),
            Box::new([
                Declaration::Pragma(Box::new(Pragma::TerminationCheckPragma(
                    Range::None,
                    Box::new(TerminationCheck::Terminating),
                ))),
                type_sig("f"),
                clause("f"),
                Declaration::Pragma(Box::new(Pragma::TerminationCheckPragma(
                    Range::None,
                    Box::new(TerminationCheck::NonTerminating),
                ))),
                type_sig("g"),
                clause("g"),
            ]),
        )]);
        assert_eq!(r.unwrap_err().exception.name(), "InvalidMeasureMutual");
    }

    /* ---------------------------------------------------------------- */
    /* with-clauses and ellipses                                         */
    /* ---------------------------------------------------------------- */

    #[test]
    fn a_with_clause_without_sub_clauses_is_an_error() {
        let with = vec![crate::common::Named::new(None, default_arg(u()))];
        assert_eq!(
            fails(vec![type_sig("f"), clause_with("f", with)]),
            "MissingWithClauses"
        );
    }

    /* ---------------------------------------------------------------- */
    /* Round-tripping                                                    */
    /* ---------------------------------------------------------------- */

    #[test]
    fn not_so_nice_declarations_recovers_the_shape_of_a_signature() {
        let ds = ok(vec![Declaration::Postulate(
            kw(),
            Box::new([type_sig("A")]),
        )]);
        let back = not_so_nice_declarations(ds.into_iter().next().unwrap());
        assert!(matches!(back.head(), Declaration::TypeSig(_)));
    }

    #[test]
    fn nice_has_abstract_reports_definitions_only() {
        let ds = ok(vec![Declaration::Abstract(
            kw(),
            Box::new([type_sig("f"), clause("f")]),
        )]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block")
        };
        // A signature is not a definition, so upstream reports `Nothing`.
        assert_eq!(nice_has_abstract(&m.decls[0]), None);
        assert_eq!(
            nice_has_abstract(&m.decls[1]),
            Some(IsAbstract::AbstractDef)
        );
    }

    /* ---------------------------------------------------------------- */
    /* Declaration kinds                                                 */
    /* ---------------------------------------------------------------- */

    #[test]
    fn decl_kind_classifies_signatures_and_definitions() {
        let ds = ok(vec![type_sig("f"), clause("f")]);
        let [NiceDeclaration::NiceMutual(_, m)] = ds.as_slice() else {
            panic!("expected a mutual block")
        };
        assert!(matches!(decl_kind(&m.decls[0]), DeclKind::LoneSigDecl(..)));
        assert!(matches!(decl_kind(&m.decls[1]), DeclKind::LoneDefs(..)));
        assert_eq!(decl_kind(&ds[0]), DeclKind::OtherDecl);
    }
}
