//! The reflection rows of `coreBuiltins` (`TypeChecking/Rules/Builtin.hs:77`
//! to `:403`): every `BUILTIN` that `Agda/Builtin/Reflection.agda` binds.
//!
//! These are split out of [`crate::rules::builtin`] only because there are a
//! hundred of them and each is one line upstream.  Every row is one of the
//! three plain descriptors — `BuiltinData`, `BuiltinDataCons`,
//! `BuiltinPostulate` — and [`crate::rules::builtin::bind_builtin_info`]
//! already runs upstream's checks for each of those in full (`checkExpr e t`,
//! then `inductiveCheck` for data, the `A.Con` shape for a constructor, the
//! `Axiom{}` shape for a postulate).  No reflection row has a verification
//! hook upstream, so the *type* is the whole content of a row, and the types
//! are transcribed below in upstream's own combinator vocabulary.
//!
//! # The type language
//!
//! Upstream writes these types with `-->`, `hPi`, `el`, `elV`, `tsetL`,
//! `tlist`, `targ`, `tabs`, `tpair`, `tTCM` and `tTCM_` (the `where` block at
//! `Rules/Builtin.hs:405`), using **raw de Bruijn indices** (`varM 0`) and the
//! non-dependent `-->`, so an index never shifts under an arrow.  [`RTy`] and
//! [`RTm`] are those combinators as data, interpreted by [`ty`] and [`tm`];
//! a `Var(i)` here is exactly upstream's `varM i` at the same position.
//!
//! **A missing builtin is upstream's error.**  `primAgdaTerm` and friends are
//! `getBuiltin`, which raises `NoBindingForBuiltin` when the pragma has not
//! run yet; [`tm`]'s `B` arm does the same through `get_builtin_`.  The order
//! in which `Agda/Builtin/Reflection.agda` binds them is the order upstream
//! needs too.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::get_builtin_;
use crate::rules::builtin::BuiltinDescriptor;
use crate::syntax_internal::{Abs, Dom, Elim, NamedNameId, PlusLevel, TermId, Tier, Type, Univ};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{self, default_arg_info, Hiding};

/// A type, in upstream's `Rules/Builtin.hs` combinators.
pub enum RTy {
    /// `tset = return $ sort (mkType 0)`.
    Set0,
    /// `tsetL l = return $ sort (varSort l)`.
    SetL(u32),
    /// `tsetOmega = return $ sort $ Inf UType 0`.
    SetOmega,
    /// `el t = El (mkType 0) <$> t`.
    El(&'static RTm),
    /// `elV x a = El (varSort x) <$> a`.
    ElV(u32, &'static RTm),
    /// `elInf t = El (Inf UType 0) <$> t`.
    ElInf(&'static RTm),
    /// `a --> b`: `garr`, a `NoAbs` codomain.
    Arrow(&'static RTy, &'static RTy),
    /// `hPi n a b`.
    HPi(&'static str, &'static RTy, &'static RTy),
}

/// A term, in the same vocabulary.
pub enum RTm {
    /// `varM i`.
    Var(u32),
    /// `primX`, i.e. `getBuiltin builtinX`: the term the pragma stored.
    B(BuiltinId),
    /// `f <@> x`.
    App(&'static RTm, &'static RTm),
    /// `f <#> x`.
    HApp(&'static RTm, &'static RTm),
    /// `unEl <$> t`.
    UnEl(&'static RTy),
    /// `Lam defaultArgInfo (NoAbs "_" t)` when `false`, `(Abs "_" t)` when
    /// `true`.  The body of an `Abs` here is always closed, as upstream's
    /// `Lam defaultArgInfo . Abs "_" <$> primBool` is.
    Lam(bool, &'static RTm),
}

use RTm::{App, HApp, Lam, UnEl, Var, B};
use RTy::{Arrow, El, ElInf, ElV, HPi, Set0, SetL, SetOmega};

/// `tm`: build a term.
fn tm(tc: &mut Tc<'_>, t: &RTm) -> TCM<TermId> {
    Ok(match t {
        Var(i) => tc.st.terms.var(Tier::Scratch, *i, &[]),
        B(b) => get_builtin_(tc.st, *b)?,
        App(f, x) | HApp(f, x) => {
            let f = tm(tc, f)?;
            let x = tm(tc, x)?;
            let mut info = default_arg_info();
            if matches!(t, HApp(..)) {
                info.hiding = Hiding::Hidden;
            }
            let info = tc.st.terms.intern_arg_info(info);
            crate::substitute::apply_elims(
                &mut tc.st.terms,
                Tier::Scratch,
                f,
                &[Elim::Apply(info, x)],
            )
        }
        UnEl(a) => ty(tc, a)?.term,
        Lam(dep, body) => {
            let body = tm(tc, body)?;
            let info = tc.st.terms.intern_arg_info(default_arg_info());
            let name = agda_utils::intern("_");
            let abs = if *dep {
                Abs::abs(name, body)
            } else {
                Abs::no_abs(name, body)
            };
            tc.st.terms.lam(Tier::Scratch, info, abs)
        }
    })
}

/// `sort s`: `El (univSort s) (Sort s)`.
fn sort_as_type(tc: &mut Tc<'_>, s: crate::syntax_internal::SortId) -> Type {
    let us = crate::conversion::sorts::univ_sort_of(tc, Tier::Scratch, s)
        .unwrap_or_else(|_| tc.st.terms.univ_sort_of(Tier::Scratch, s));
    let term = tc.st.terms.sort_term(Tier::Scratch, s);
    Type { sort: us, term }
}

/// `varSort n = Type $ atomicLevel $ var n`.
fn var_sort(tc: &mut Tc<'_>, n: u32) -> crate::syntax_internal::SortId {
    let v = tc.st.terms.var(Tier::Scratch, n, &[]);
    let l = tc
        .st
        .terms
        .max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: v }]);
    tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l)
}

fn set0(tc: &mut Tc<'_>) -> crate::syntax_internal::SortId {
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0)
}

/// `ty`: build a type.
pub fn ty(tc: &mut Tc<'_>, t: &RTy) -> TCM<Type> {
    Ok(match t {
        Set0 => {
            let s = set0(tc);
            sort_as_type(tc, s)
        }
        SetL(l) => {
            let s = var_sort(tc, *l);
            sort_as_type(tc, s)
        }
        SetOmega => {
            let s = tc.st.terms.inf_sort(Tier::Scratch, Univ::UType, 0);
            sort_as_type(tc, s)
        }
        El(a) => {
            let term = tm(tc, a)?;
            Type {
                sort: set0(tc),
                term,
            }
        }
        ElV(x, a) => {
            let term = tm(tc, a)?;
            Type {
                sort: var_sort(tc, *x),
                term,
            }
        }
        ElInf(a) => {
            let term = tm(tc, a)?;
            Type {
                sort: tc.st.terms.inf_sort(Tier::Scratch, Univ::UType, 0),
                term,
            }
        }
        // `garr`: `El (funSort (getSort a) (getSort b)) (Pi (defaultDom a) (NoAbs "_" b))`.
        Arrow(a, b) => {
            let a = ty(tc, a)?;
            let b = ty(tc, b)?;
            let info = tc.st.terms.intern_arg_info(default_arg_info());
            let dom = tc.st.terms.alloc_dom(
                Tier::Scratch,
                Dom {
                    info,
                    name: NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(a.sort),
                    value: a.term,
                },
            );
            let s = crate::conversion::sorts::fun_sort_of(tc, Tier::Scratch, a.sort, b.sort)
                .unwrap_or_else(|_| tc.st.terms.fun_sort(Tier::Scratch, a.sort, b.sort));
            let term = tc
                .st
                .terms
                .pi(Tier::Scratch, dom, Abs::no_abs(agda_utils::intern("_"), b));
            Type { sort: s, term }
        }
        // `hPi n a b = gpi (setHiding Hidden defaultArgInfo) n a b`.
        HPi(name, a, body) => {
            let a = ty(tc, a)?;
            let body = ty(tc, body)?;
            let mut info = default_arg_info();
            info.hiding = common::Hiding::Hidden;
            let info = tc.st.terms.intern_arg_info(info);
            let dom = tc.st.terms.alloc_dom(
                Tier::Scratch,
                Dom {
                    info,
                    name: NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(a.sort),
                    value: a.term,
                },
            );
            let sym = agda_utils::intern(name);
            let cod = Abs::abs(sym, body.sort);
            let s = crate::conversion::sorts::pi_sort_of(tc, Tier::Scratch, a.sort, cod)
                .unwrap_or_else(|_| tc.st.terms.pi_sort(Tier::Scratch, dom, a.sort, cod));
            let term = tc.st.terms.pi(Tier::Scratch, dom, Abs::abs(sym, body));
            Type { sort: s, term }
        }
    })
}

/* -------------------------------------------------------------------------- */
/* The `where` block of `coreBuiltins`, transcribed                           */
/* -------------------------------------------------------------------------- */

use BuiltinId as I;

macro_rules! el {
    ($b:expr) => {
        El(&B($b))
    };
}

const V0: RTm = Var(0);
/// `tv0 = el v0`.
const TV0: RTy = El(&V0);
const T_NAT: RTy = el!(I::BuiltinNat);
const T_WORD64: RTy = el!(I::BuiltinWord64);
const T_FLOAT: RTy = el!(I::BuiltinFloat);
const T_CHAR: RTy = el!(I::BuiltinChar);
const T_STRING: RTy = el!(I::BuiltinString);
const T_QNAME: RTy = el!(I::BuiltinQName);
const T_META: RTy = el!(I::BuiltinAgdaMeta);
const T_BOOL: RTy = el!(I::BuiltinBool);
const T_LEVEL: RTy = el!(I::BuiltinLevel);
const T_HIDING: RTy = el!(I::BuiltinHiding);
const T_RELEVANCE: RTy = el!(I::BuiltinRelevance);
const T_QUANTITY: RTy = el!(I::BuiltinQuantity);
const T_MODALITY: RTy = el!(I::BuiltinModality);
const T_ASSOC: RTy = el!(I::BuiltinAssoc);
const T_PREC: RTy = el!(I::BuiltinPrecedence);
const T_FIXITY: RTy = el!(I::BuiltinFixity);
const T_ARGINFO: RTy = el!(I::BuiltinArgInfo);
/// `tterm = el primAgdaTerm`; `ttype` is the same thing.
const T_TERM: RTy = el!(I::BuiltinAgdaTerm);
const T_TYPE: RTy = T_TERM;
const T_SORT: RTy = el!(I::BuiltinAgdaSort);
const T_DEFN: RTy = el!(I::BuiltinAgdaDefinition);
const T_LITERAL: RTy = el!(I::BuiltinAgdaLiteral);
const T_PAT: RTy = el!(I::BuiltinAgdaPattern);
const T_CLAUSE: RTy = el!(I::BuiltinAgdaClause);
const T_ERRORPART: RTy = el!(I::BuiltinAgdaErrorPart);
const T_BLOCKER: RTy = el!(I::BuiltinAgdaBlocker);

const UNIT: RTm = B(I::BuiltinUnit);
const LZERO: RTm = B(I::BuiltinLevelZero);

/// `tlist x = el $ list (fmap unEl x)`, `list t = primList <@> t`.
macro_rules! tlist {
    ($x:expr) => {
        App(&B(I::BuiltinList), &UnEl($x))
    };
}
/// `targ x = el (arg (fmap unEl x))`, `arg t = primArg <@> t`.
macro_rules! targ {
    ($x:expr) => {
        App(&B(I::BuiltinArg), &UnEl($x))
    };
}
/// `tabs x = el (primAbs <@> fmap unEl x)`.
macro_rules! tabs {
    ($x:expr) => {
        App(&B(I::BuiltinAbs), &UnEl($x))
    };
}

const T_LIST_CLAUSE: RTy = El(&tlist!(&T_CLAUSE));
const T_LIST_QNAME: RTy = El(&tlist!(&T_QNAME));
const T_LIST_ERRORPART: RTy = El(&tlist!(&T_ERRORPART));
const T_LIST_BLOCKER: RTy = El(&tlist!(&T_BLOCKER));
const T_ARG_PAT: RTy = El(&targ!(&T_PAT));
const T_LIST_ARG_PAT: RTy = El(&tlist!(&T_ARG_PAT));
const T_ARG_TYPE: RTy = El(&targ!(&T_TYPE));
const T_ARG_QNAME: RTy = El(&targ!(&T_QNAME));
const T_LIST_ARG_QNAME: RTy = El(&tlist!(&T_ARG_QNAME));
const T_ABS_TYPE: RTy = El(&tabs!(&T_TYPE));
const T_ABS_TERM: RTy = El(&tabs!(&T_TERM));
/// `targs = el (list (arg primAgdaTerm))`.
const T_ARGS: RTy = El(&App(&B(I::BuiltinList), &App(&B(I::BuiltinArg), &B(I::BuiltinAgdaTerm))));

/// `tpair lzero lzero x y = el $ primSigma <#> lzero <#> lzero <@> unEl x <@> Lam NoAbs (unEl y)`.
macro_rules! tpair0 {
    ($x:expr, $y:expr) => {
        El(&App(
            &App(
                &HApp(&HApp(&B(I::BuiltinSigma), &LZERO), &LZERO),
                &UnEl($x),
            ),
            &Lam(false, &UnEl($y)),
        ))
    };
}

/// `ttelescope = tlist (tpair primLevelZero primLevelZero tstring (targ ttype))`.
const T_TELE_ENTRY: RTy = tpair0!(&T_STRING, &T_ARG_TYPE);
const T_TELESCOPE: RTy = El(&tlist!(&T_TELE_ENTRY));

/// `tTCM l a = elV l (primAgdaTCM <#> varM l <@> a)`.
macro_rules! ttcm {
    ($l:expr, $a:expr) => {
        ElV($l, &App(&HApp(&B(I::BuiltinAgdaTCM), &Var($l)), $a))
    };
}
/// `tTCM_ a = el (primAgdaTCM <#> primLevelZero <@> a)`.
macro_rules! ttcm_ {
    ($a:expr) => {
        El(&App(&HApp(&B(I::BuiltinAgdaTCM), &LZERO), $a))
    };
}

/// `hPi "a" tlevel $ hPi "A" (tsetL 0) $ body`: the prefix of most TC
/// primitives' types.
macro_rules! poly_a {
    ($body:expr) => {
        HPi("a", &T_LEVEL, &HPi("A", &SetL(0), $body))
    };
}

const TCM_UNIT: RTy = ttcm_!(&UNIT);
const TCM_TERM: RTy = ttcm_!(&B(I::BuiltinAgdaTerm));
/// `tTCM 1 (varM 0)`, under `poly_a`.
const TCM_1_0: RTy = ttcm!(1, &V0);
/// `tTCM 1 (varM 0) --> tTCM 1 (varM 0)`.
const TCM_ENDO: RTy = Arrow(&TCM_1_0, &TCM_1_0);

macro_rules! arr {
    ($a:expr, $b:expr) => {
        Arrow($a, $b)
    };
}

/// One row's type, as an `fn` the descriptor table can hold.
macro_rules! rows {
    ($($name:ident = $spec:expr;)*) => {
        $(
            fn $name(tc: &mut Tc<'_>) -> TCM<Type> {
                const SPEC: RTy = $spec;
                ty(tc, &SPEC)
            }
        )*
    };
}

rows! {
    t_set = Set0;
    t_set_to_set = arr!(&Set0, &Set0);
    // ---- data types' own constructors (`BuiltinDataCons`) -------------
    t_arg_arg = HPi("A", &Set0, &arr!(&T_ARGINFO, &arr!(&TV0, &El(&targ!(&TV0)))));
    t_abs_abs = HPi("A", &Set0, &arr!(&T_STRING, &arr!(&TV0, &El(&tabs!(&TV0)))));
    t_arg_arg_info = arr!(&T_HIDING, &arr!(&T_MODALITY, &T_ARGINFO));
    t_term_var = arr!(&T_NAT, &arr!(&T_ARGS, &T_TERM));
    t_term_lam = arr!(&T_HIDING, &arr!(&T_ABS_TERM, &T_TERM));
    t_term_ext_lam = arr!(&T_LIST_CLAUSE, &arr!(&T_ARGS, &T_TERM));
    t_term_def = arr!(&T_QNAME, &arr!(&T_ARGS, &T_TERM));
    t_term_pi = arr!(&T_ARG_TYPE, &arr!(&T_ABS_TYPE, &T_TERM));
    t_term_sort = arr!(&T_SORT, &T_TERM);
    t_term_lit = arr!(&T_LITERAL, &T_TERM);
    t_term_meta = arr!(&T_META, &arr!(&T_ARGS, &T_TERM));
    t_term = T_TERM;
    t_lit_nat = arr!(&T_NAT, &T_LITERAL);
    t_lit_word64 = arr!(&T_WORD64, &T_LITERAL);
    t_lit_float = arr!(&T_FLOAT, &T_LITERAL);
    t_lit_char = arr!(&T_CHAR, &T_LITERAL);
    t_lit_string = arr!(&T_STRING, &T_LITERAL);
    t_lit_qname = arr!(&T_QNAME, &T_LITERAL);
    t_lit_meta = arr!(&T_META, &T_LITERAL);
    t_hiding = T_HIDING;
    t_relevance = T_RELEVANCE;
    t_quantity = T_QUANTITY;
    t_modality_con = arr!(&T_RELEVANCE, &arr!(&T_QUANTITY, &T_MODALITY));
    t_assoc = T_ASSOC;
    t_prec_related = arr!(&T_FLOAT, &T_PREC);
    t_prec = T_PREC;
    t_fixity_fixity = arr!(&T_ASSOC, &arr!(&T_PREC, &T_FIXITY));
    t_term_to_sort = arr!(&T_TERM, &T_SORT);
    t_nat_to_sort = arr!(&T_NAT, &T_SORT);
    t_sort = T_SORT;
    t_pat_var = arr!(&T_NAT, &T_PAT);
    t_pat_con = arr!(&T_QNAME, &arr!(&T_LIST_ARG_PAT, &T_PAT));
    t_pat_dot = arr!(&T_TERM, &T_PAT);
    t_pat_lit = arr!(&T_LITERAL, &T_PAT);
    t_pat_proj = arr!(&T_QNAME, &T_PAT);
    t_clause_clause = arr!(&T_TELESCOPE, &arr!(&T_LIST_ARG_PAT, &arr!(&T_TERM, &T_CLAUSE)));
    t_clause_absurd = arr!(&T_TELESCOPE, &arr!(&T_LIST_ARG_PAT, &T_CLAUSE));
    t_def_fun = arr!(&T_LIST_CLAUSE, &T_DEFN);
    t_def_data = arr!(&T_NAT, &arr!(&T_LIST_QNAME, &T_DEFN));
    t_def_con = arr!(&T_QNAME, &arr!(&T_QUANTITY, &T_DEFN));
    t_def_record = arr!(&T_QNAME, &arr!(&T_LIST_ARG_QNAME, &T_DEFN));
    t_defn = T_DEFN;
    t_err_string = arr!(&T_STRING, &T_ERRORPART);
    t_err_term = arr!(&T_TERM, &T_ERRORPART);
    t_err_patt = arr!(&T_PAT, &T_ERRORPART);
    t_err_name = arr!(&T_QNAME, &T_ERRORPART);
    t_blocker_list = arr!(&T_LIST_BLOCKER, &T_BLOCKER);
    t_blocker_meta = arr!(&T_META, &T_BLOCKER);

    // ---- the TC monad (`builtinPostulate`) ---------------------------
    t_tcm = HPi("a", &T_LEVEL, &arr!(&SetL(0), &SetL(0)));
    t_tcm_return = poly_a!(&arr!(&ElV(1, &V0), &TCM_1_0));
    t_tcm_bind = HPi("a", &T_LEVEL, &HPi("b", &T_LEVEL, &HPi("A", &SetL(1), &HPi("B", &SetL(1),
        &arr!(&ttcm!(3, &Var(1)), &arr!(&arr!(&ElV(3, &Var(1)), &ttcm!(2, &V0)), &ttcm!(2, &V0)))))));
    t_tcm_unify = arr!(&T_TERM, &arr!(&T_TERM, &TCM_UNIT));
    t_tcm_type_error = poly_a!(&arr!(&T_LIST_ERRORPART, &TCM_1_0));
    t_tcm_infer_type = arr!(&T_TERM, &TCM_TERM);
    t_tcm_check_type = arr!(&T_TERM, &arr!(&T_TYPE, &TCM_TERM));
    t_tcm_catch_error = poly_a!(&arr!(&TCM_1_0, &TCM_ENDO));
    t_tcm_get_context = ttcm_!(&UnEl(&T_TELESCOPE));
    t_tcm_extend_context = poly_a!(&arr!(&T_STRING, &arr!(&T_ARG_TYPE, &TCM_ENDO)));
    t_tcm_in_context = poly_a!(&arr!(&T_TELESCOPE, &TCM_ENDO));
    t_tcm_fresh_name = arr!(&T_STRING, &ttcm_!(&B(I::BuiltinQName)));
    t_tcm_declare_def = arr!(&T_ARG_QNAME, &arr!(&T_TYPE, &TCM_UNIT));
    t_tcm_declare_data = arr!(&T_QNAME, &arr!(&T_NAT, &arr!(&T_TYPE, &TCM_UNIT)));
    t_tcm_define_data = arr!(&T_QNAME,
        &arr!(&El(&tlist!(&tpair0!(&T_QNAME, &tpair0!(&T_QUANTITY, &T_TYPE)))), &TCM_UNIT));
    t_tcm_define_fun = arr!(&T_QNAME, &arr!(&T_LIST_CLAUSE, &TCM_UNIT));
    t_tcm_get_type = arr!(&T_QNAME, &TCM_TERM);
    t_tcm_get_definition = arr!(&T_QNAME, &ttcm_!(&B(I::BuiltinAgdaDefinition)));
    t_tcm_quote_term = poly_a!(&arr!(&ElV(1, &V0), &TCM_TERM));
    t_tcm_unquote_term = poly_a!(&arr!(&T_TERM, &TCM_1_0));
    t_tcm_quote_omega_term = HPi("A", &SetOmega, &arr!(&ElInf(&V0), &TCM_TERM));
    t_tcm_block = poly_a!(&arr!(&T_BLOCKER, &TCM_1_0));
    t_tcm_commit = TCM_UNIT;
    t_tcm_is_macro = arr!(&T_QNAME, &ttcm_!(&B(I::BuiltinBool)));
    t_tcm_with_bool = poly_a!(&arr!(&T_BOOL, &TCM_ENDO));
    t_tcm_with_reduce_defs = poly_a!(&arr!(&tpair0!(&T_BOOL, &T_LIST_QNAME), &TCM_ENDO));
    t_tcm_ask_bool = ttcm_!(&UnEl(&T_BOOL));
    t_tcm_ask_reduce_defs = ttcm_!(&UnEl(&tpair0!(&T_BOOL, &T_LIST_QNAME)));
    t_tcm_format_error_parts = arr!(&T_LIST_ERRORPART, &ttcm_!(&B(I::BuiltinString)));
    t_tcm_debug_print = arr!(&T_STRING, &arr!(&T_NAT, &arr!(&T_LIST_ERRORPART, &TCM_UNIT)));
    t_tcm_endo = poly_a!(&TCM_ENDO);
    t_tcm_run_speculative = poly_a!(&arr!(
        &ttcm!(1, &App(&App(&HApp(&HApp(&B(I::BuiltinSigma), &Var(1)), &LZERO), &V0),
                    &Lam(true, &B(I::BuiltinBool)))),
        &TCM_1_0));
    t_tcm_exec = arr!(&T_STRING, &arr!(&El(&tlist!(&T_STRING)), &arr!(&T_STRING,
        &ttcm_!(&App(&App(&HApp(&HApp(&B(I::BuiltinSigma), &LZERO), &LZERO), &B(I::BuiltinNat)),
            &Lam(true, &App(&App(&HApp(&HApp(&B(I::BuiltinSigma), &LZERO), &LZERO),
                &B(I::BuiltinString)), &Lam(true, &B(I::BuiltinString)))))))));
    t_tcm_check_from_string = arr!(&T_STRING, &arr!(&T_TYPE, &TCM_TERM));
    t_tcm_get_instances = arr!(&T_META, &ttcm_!(&App(&B(I::BuiltinList), &B(I::BuiltinAgdaTerm))));
    t_tcm_pragma_foreign = arr!(&T_STRING, &arr!(&T_STRING, &TCM_UNIT));
    t_tcm_pragma_compile = arr!(&T_STRING, &arr!(&T_QNAME, &arr!(&T_STRING, &TCM_UNIT)));
}

/// `findBuiltinInfo`, for the reflection rows only.  `None` for anything else.
#[must_use]
pub fn find(b: BuiltinId) -> Option<BuiltinDescriptor> {
    use BuiltinDescriptor as D;
    let rel = common::relevant();
    Some(match b {
        // ---- `BuiltinData` -------------------------------------------------
        I::BuiltinArg => D::Data(t_set_to_set, &[I::BuiltinArgArg]),
        I::BuiltinAbs => D::Data(t_set_to_set, &[I::BuiltinAbsAbs]),
        I::BuiltinArgInfo => D::Data(t_set, &[I::BuiltinArgArgInfo]),
        I::BuiltinAgdaLiteral => D::Data(
            t_set,
            &[
                I::BuiltinAgdaLitNat,
                I::BuiltinAgdaLitWord64,
                I::BuiltinAgdaLitFloat,
                I::BuiltinAgdaLitChar,
                I::BuiltinAgdaLitString,
                I::BuiltinAgdaLitQName,
                I::BuiltinAgdaLitMeta,
            ],
        ),
        I::BuiltinAgdaPattern => D::Data(
            t_set,
            &[
                I::BuiltinAgdaPatVar,
                I::BuiltinAgdaPatCon,
                I::BuiltinAgdaPatDot,
                I::BuiltinAgdaPatLit,
                I::BuiltinAgdaPatProj,
                I::BuiltinAgdaPatAbsurd,
            ],
        ),
        I::BuiltinAgdaSort => D::Data(
            t_set,
            &[
                I::BuiltinAgdaSortSet,
                I::BuiltinAgdaSortLit,
                I::BuiltinAgdaSortProp,
                I::BuiltinAgdaSortPropLit,
                I::BuiltinAgdaSortInf,
                I::BuiltinAgdaSortUnsupported,
            ],
        ),
        I::BuiltinAgdaTerm => D::Data(
            t_set,
            &[
                I::BuiltinAgdaTermVar,
                I::BuiltinAgdaTermLam,
                I::BuiltinAgdaTermExtLam,
                I::BuiltinAgdaTermDef,
                I::BuiltinAgdaTermCon,
                I::BuiltinAgdaTermPi,
                I::BuiltinAgdaTermSort,
                I::BuiltinAgdaTermLit,
                I::BuiltinAgdaTermMeta,
                I::BuiltinAgdaTermUnsupported,
            ],
        ),
        I::BuiltinAgdaErrorPart => D::Data(
            t_set,
            &[
                I::BuiltinAgdaErrorPartString,
                I::BuiltinAgdaErrorPartTerm,
                I::BuiltinAgdaErrorPartPatt,
                I::BuiltinAgdaErrorPartName,
            ],
        ),
        I::BuiltinAgdaBlocker => D::Data(
            t_set,
            &[I::BuiltinAgdaBlockerAll, I::BuiltinAgdaBlockerAny, I::BuiltinAgdaBlockerMeta],
        ),
        I::BuiltinHiding => {
            D::Data(t_set, &[I::BuiltinHidden, I::BuiltinInstance, I::BuiltinVisible])
        }
        I::BuiltinRelevance => D::Data(t_set, &[I::BuiltinRelevant, I::BuiltinIrrelevant]),
        I::BuiltinQuantity => D::Data(t_set, &[I::BuiltinQuantity0, I::BuiltinQuantityOmega]),
        I::BuiltinModality => D::Data(t_set, &[I::BuiltinModalityConstructor]),
        I::BuiltinAssoc => D::Data(
            t_set,
            &[I::BuiltinAssocLeft, I::BuiltinAssocRight, I::BuiltinAssocNon],
        ),
        I::BuiltinPrecedence => {
            D::Data(t_set, &[I::BuiltinPrecRelated, I::BuiltinPrecUnrelated])
        }
        I::BuiltinFixity => D::Data(t_set, &[I::BuiltinFixityFixity]),
        I::BuiltinAgdaClause => {
            D::Data(t_set, &[I::BuiltinAgdaClauseClause, I::BuiltinAgdaClauseAbsurd])
        }
        I::BuiltinAgdaDefinition => D::Data(
            t_set,
            &[
                I::BuiltinAgdaDefinitionFunDef,
                I::BuiltinAgdaDefinitionDataDef,
                I::BuiltinAgdaDefinitionDataConstructor,
                I::BuiltinAgdaDefinitionRecordDef,
                I::BuiltinAgdaDefinitionPostulate,
                I::BuiltinAgdaDefinitionPrimitive,
            ],
        ),

        // ---- `BuiltinDataCons` --------------------------------------------
        I::BuiltinArgArg => D::DataCons(t_arg_arg),
        I::BuiltinAbsAbs => D::DataCons(t_abs_abs),
        I::BuiltinArgArgInfo => D::DataCons(t_arg_arg_info),
        I::BuiltinAgdaTermVar => D::DataCons(t_term_var),
        I::BuiltinAgdaTermLam => D::DataCons(t_term_lam),
        I::BuiltinAgdaTermExtLam => D::DataCons(t_term_ext_lam),
        I::BuiltinAgdaTermDef | I::BuiltinAgdaTermCon => D::DataCons(t_term_def),
        I::BuiltinAgdaTermPi => D::DataCons(t_term_pi),
        I::BuiltinAgdaTermSort => D::DataCons(t_term_sort),
        I::BuiltinAgdaTermLit => D::DataCons(t_term_lit),
        I::BuiltinAgdaTermMeta => D::DataCons(t_term_meta),
        I::BuiltinAgdaTermUnsupported => D::DataCons(t_term),
        I::BuiltinAgdaLitNat => D::DataCons(t_lit_nat),
        I::BuiltinAgdaLitWord64 => D::DataCons(t_lit_word64),
        I::BuiltinAgdaLitFloat => D::DataCons(t_lit_float),
        I::BuiltinAgdaLitChar => D::DataCons(t_lit_char),
        I::BuiltinAgdaLitString => D::DataCons(t_lit_string),
        I::BuiltinAgdaLitQName => D::DataCons(t_lit_qname),
        I::BuiltinAgdaLitMeta => D::DataCons(t_lit_meta),
        I::BuiltinHidden | I::BuiltinInstance | I::BuiltinVisible => D::DataCons(t_hiding),
        I::BuiltinRelevant | I::BuiltinIrrelevant => D::DataCons(t_relevance),
        I::BuiltinQuantity0 | I::BuiltinQuantityOmega => D::DataCons(t_quantity),
        I::BuiltinModalityConstructor => D::DataCons(t_modality_con),
        I::BuiltinAssocLeft | I::BuiltinAssocRight | I::BuiltinAssocNon => D::DataCons(t_assoc),
        I::BuiltinPrecRelated => D::DataCons(t_prec_related),
        I::BuiltinPrecUnrelated => D::DataCons(t_prec),
        I::BuiltinFixityFixity => D::DataCons(t_fixity_fixity),
        I::BuiltinAgdaSortSet | I::BuiltinAgdaSortProp => D::DataCons(t_term_to_sort),
        I::BuiltinAgdaSortLit | I::BuiltinAgdaSortPropLit | I::BuiltinAgdaSortInf => {
            D::DataCons(t_nat_to_sort)
        }
        I::BuiltinAgdaSortUnsupported => D::DataCons(t_sort),
        I::BuiltinAgdaPatVar | I::BuiltinAgdaPatAbsurd => D::DataCons(t_pat_var),
        I::BuiltinAgdaPatCon => D::DataCons(t_pat_con),
        I::BuiltinAgdaPatDot => D::DataCons(t_pat_dot),
        I::BuiltinAgdaPatLit => D::DataCons(t_pat_lit),
        I::BuiltinAgdaPatProj => D::DataCons(t_pat_proj),
        I::BuiltinAgdaClauseClause => D::DataCons(t_clause_clause),
        I::BuiltinAgdaClauseAbsurd => D::DataCons(t_clause_absurd),
        I::BuiltinAgdaDefinitionFunDef => D::DataCons(t_def_fun),
        I::BuiltinAgdaDefinitionDataDef => D::DataCons(t_def_data),
        I::BuiltinAgdaDefinitionDataConstructor => D::DataCons(t_def_con),
        I::BuiltinAgdaDefinitionRecordDef => D::DataCons(t_def_record),
        I::BuiltinAgdaDefinitionPostulate | I::BuiltinAgdaDefinitionPrimitive => {
            D::DataCons(t_defn)
        }
        I::BuiltinAgdaErrorPartString => D::DataCons(t_err_string),
        I::BuiltinAgdaErrorPartTerm => D::DataCons(t_err_term),
        I::BuiltinAgdaErrorPartPatt => D::DataCons(t_err_patt),
        I::BuiltinAgdaErrorPartName => D::DataCons(t_err_name),
        I::BuiltinAgdaBlockerAny | I::BuiltinAgdaBlockerAll => D::DataCons(t_blocker_list),
        I::BuiltinAgdaBlockerMeta => D::DataCons(t_blocker_meta),

        // ---- `builtinPostulate` -------------------------------------------
        I::BuiltinAgdaTCM => D::Postulate(rel, t_tcm),
        I::BuiltinAgdaTCMReturn => D::Postulate(rel, t_tcm_return),
        I::BuiltinAgdaTCMBind => D::Postulate(rel, t_tcm_bind),
        I::BuiltinAgdaTCMUnify => D::Postulate(rel, t_tcm_unify),
        I::BuiltinAgdaTCMTypeError => D::Postulate(rel, t_tcm_type_error),
        I::BuiltinAgdaTCMInferType
        | I::BuiltinAgdaTCMNormalise
        | I::BuiltinAgdaTCMReduce => D::Postulate(rel, t_tcm_infer_type),
        I::BuiltinAgdaTCMCheckType => D::Postulate(rel, t_tcm_check_type),
        I::BuiltinAgdaTCMCatchError => D::Postulate(rel, t_tcm_catch_error),
        I::BuiltinAgdaTCMGetContext => D::Postulate(rel, t_tcm_get_context),
        I::BuiltinAgdaTCMExtendContext => D::Postulate(rel, t_tcm_extend_context),
        I::BuiltinAgdaTCMInContext => D::Postulate(rel, t_tcm_in_context),
        I::BuiltinAgdaTCMFreshName => D::Postulate(rel, t_tcm_fresh_name),
        I::BuiltinAgdaTCMDeclareDef | I::BuiltinAgdaTCMDeclarePostulate => {
            D::Postulate(rel, t_tcm_declare_def)
        }
        I::BuiltinAgdaTCMDeclareData => D::Postulate(rel, t_tcm_declare_data),
        I::BuiltinAgdaTCMDefineData => D::Postulate(rel, t_tcm_define_data),
        I::BuiltinAgdaTCMDefineFun => D::Postulate(rel, t_tcm_define_fun),
        I::BuiltinAgdaTCMGetType => D::Postulate(rel, t_tcm_get_type),
        I::BuiltinAgdaTCMGetDefinition => D::Postulate(rel, t_tcm_get_definition),
        I::BuiltinAgdaTCMQuoteTerm => D::Postulate(rel, t_tcm_quote_term),
        I::BuiltinAgdaTCMUnquoteTerm => D::Postulate(rel, t_tcm_unquote_term),
        I::BuiltinAgdaTCMQuoteOmegaTerm => D::Postulate(rel, t_tcm_quote_omega_term),
        I::BuiltinAgdaTCMBlock => D::Postulate(rel, t_tcm_block),
        I::BuiltinAgdaTCMCommit | I::BuiltinAgdaTCMSolveInstances => {
            D::Postulate(rel, t_tcm_commit)
        }
        I::BuiltinAgdaTCMIsMacro => D::Postulate(rel, t_tcm_is_macro),
        I::BuiltinAgdaTCMWithNormalisation
        | I::BuiltinAgdaTCMWithReconstructed
        | I::BuiltinAgdaTCMWithExpandLast => D::Postulate(rel, t_tcm_with_bool),
        I::BuiltinAgdaTCMWithReduceDefs => D::Postulate(rel, t_tcm_with_reduce_defs),
        I::BuiltinAgdaTCMAskNormalisation
        | I::BuiltinAgdaTCMAskReconstructed
        | I::BuiltinAgdaTCMAskExpandLast => D::Postulate(rel, t_tcm_ask_bool),
        I::BuiltinAgdaTCMAskReduceDefs => D::Postulate(rel, t_tcm_ask_reduce_defs),
        I::BuiltinAgdaTCMFormatErrorParts => D::Postulate(rel, t_tcm_format_error_parts),
        I::BuiltinAgdaTCMDebugPrint => D::Postulate(rel, t_tcm_debug_print),
        I::BuiltinAgdaTCMNoConstraints | I::BuiltinAgdaTCMWorkOnTypes => {
            D::Postulate(rel, t_tcm_endo)
        }
        I::BuiltinAgdaTCMRunSpeculative => D::Postulate(rel, t_tcm_run_speculative),
        I::BuiltinAgdaTCMExec => D::Postulate(rel, t_tcm_exec),
        I::BuiltinAgdaTCMCheckFromString => D::Postulate(rel, t_tcm_check_from_string),
        I::BuiltinAgdaTCMGetInstances => D::Postulate(rel, t_tcm_get_instances),
        I::BuiltinAgdaTCMPragmaForeign => D::Postulate(rel, t_tcm_pragma_foreign),
        I::BuiltinAgdaTCMPragmaCompile => D::Postulate(rel, t_tcm_pragma_compile),
        _ => return None,
    })
}
