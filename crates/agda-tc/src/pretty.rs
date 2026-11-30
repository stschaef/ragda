//! Mirrors `Agda.TypeChecking.Pretty`: the type-checker-level pretty printer.
//!
//! **Skeleton.** The port plan put this in Wave 0 for one
//! reason: "everything constructs errors; stub it early or every wave blocks on
//! it". So what is here is the *interface* — [`MonadPretty`], [`PrettyTCM`],
//! and impls for every type that exists today — not the finished printer. Each
//! later wave fills in the instances for the types it introduces.
//!
//! This is **not** `Agda.Syntax.Concrete.Pretty` (that is
//! `agda_syntax::concrete::pretty`, a different module ported separately), and
//! it is not `Agda.Syntax.Common.Pretty` either. The relationship is:
//!
//! * `agda_syntax::common::pretty` is the `Doc` algebra and the plain
//!   [`Pretty`] class — no context, pure syntax in, text out.
//! * This module is `PrettyTCM`: printing that needs the type checker, because
//!   it has to resolve arena handles, look a name's kind up in the signature to
//!   highlight it, and (for terms) *reify* internal syntax back to abstract
//!   and then to concrete syntax before printing it at all.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's first ~200 lines are a wrapper for every `Doc` combinator,
//! lifting it through an applicative: `sep :: [m Doc] -> m Doc`,
//! `(<+>) = liftA2 (P.<+>)`, `text = pure . P.text`, and so on. **That entire
//! section has no counterpart here and should not be added.** Its only purpose
//! is to let `TCM Doc`-valued expressions be written as if they were `Doc`; in
//! Rust the "monad" is a `&mut dyn MonadPretty` argument, printing is a
//! function call that returns a `Doc`, and the combinators from
//! `agda_syntax::common::pretty` apply directly. The one wrapper that carries
//! real content, [`superscript`], is here.
//!
//! Other deviations:
//!
//! * `MonadPretty m = MonadAbsToCon m`, a stack of ~8 classes upstream, is the
//!   object-safe trait [`MonadPretty`]: exactly the four capabilities a
//!   `PrettyTCM` instance needs. `PrettyTCM` therefore stays object-safe too,
//!   which `errors` needs in order to hold a `Box<dyn PrettyTCM>`.
//! * `prettyTCM` for `Term`/`Type`/`Sort`/`Level`/`Telescope`/`Pattern` is
//!   `prettyA <=< reify`, and neither `reify`
//!   (`Syntax.Translation.InternalToAbstract`) nor `abstractToConcrete`
//!   exists yet. Rather than leave those unimplemented — which would make
//!   every error message in Waves 1-4 a `todo!()` — [`MonadPretty::reify_term`]
//!   is a hook with a working default: a direct, unreified rendering of the
//!   internal syntax, de Bruijn indices and all. It is not what a user should
//!   ever see, but it is exactly what a developer debugging Waves 1-4 wants,
//!   and replacing it later is one method override, not a change to any
//!   caller.
//! * Where upstream's instance needs the signature (`PrettyTCM QName` picks a
//!   highlighting aspect from `defnToNameKind`), the lookup is a
//!   [`MonadPretty`] method rather than a direct `getConstInfo` call, so that
//!   this module keeps its Wave 0 property of not depending on `monad::base`.
//!   `defnToNameKind` itself therefore lives with `Defn`, not here.
//!
//! # What each later wave must add
//!
//! | wave | instances |
//! |---|---|
//! | 1 | `Closure`, `Context`, `ContextEntry`, `Judgement`, `Substitution` |
//! | 2 | `MaybeReduced`, `SplitTag`, `CompareAs` |
//! | 3 | `Constraint`, `TypeCheckingProblem`, `Candidate`, `NamedMeta` |
//! | 4 | `reify` (which replaces [`MonadPretty::reify_term`]), `NLPat`, `RewriteRule`, `DiscrimTree`, `Graph` |
//!
//! # Before you port `reify`, read this
//!
//! Measured 2026-09-15, because a brief to "go port
//! `Syntax.Translation.InternalToAbstract`, 325 of 523 interaction cases need
//! it" has now been issued at least once. Porting it *today* adds a producer
//! with no consumer, three layers deep. The three layers, nearest first:
//!
//! 1. **This module has no consumers at all.** Checked item by item, not by
//!    spot check: of its twelve public items ([`MonadPretty`], [`PrettyTCM`],
//!    [`RawPretty`], [`raw_term`], [`raw_type`], [`raw_sort`], [`raw_level`],
//!    [`dump_terms`], [`pretty_tcm_ctx`], [`pretty_tcm_list_`],
//!    [`pretty_tcm_show`], [`superscript`]), **none is named by any code
//!    outside this file.** The only three mentions anywhere are prose:
//!    `positivity::occurrence` twice and `primitive::cubical::hcompu` once,
//!    two of them saying they deliberately do *not* route through here.
//!
//!    So the "de Bruijn indices would leak into user output" hazard the bullet
//!    above worries about is **not live today**: no term-printing path reaches
//!    a user, because no term-printing path reaches anything. That also makes
//!    this file an instance of the pattern this project keeps rediscovering —
//!    a fully-ported module whose only external mention is a comment — and it
//!    should be weighed by whoever owns dead code, not silently grown.
//!
//! 2. **`reify`'s output has nowhere to go.**
//!    `agda_syntax::abstract_syntax::Expr` exists, so `reify` could be
//!    *written*; `Syntax.Translation.AbstractToConcrete` does not exist, so
//!    its result could not be printed. Both halves are needed before one goal
//!    type renders.
//!
//! 3. **No load that has a goal ever survives to print one.** This is the
//!    binding constraint, and it is not in this crate.
//!    `agda_driver::interaction::LoadResult::Checked` has no field for
//!    interaction points — its doc says the loader "has proved that it has no
//!    interaction points" — and `agda-cli`'s `PipelineLoader` reaches it only
//!    through `Verdict::Checked`, whose `checkSolvedMetas` row refuses any
//!    cone containing an unsolved interaction point. A file with a `?` is
//!    therefore refused before reification could run.
//!
//! The measurement that settles it: of the 465 `agda/test/interaction` cases
//! this port attempts, **402 answer "Cmd_load is not implemented"**, 47 answer
//! with a real error, and **11 reach the goal-list path — of which none needs
//! a reified goal type.** The intersection of "reaches a goal list" and "has a
//! goal to print" is empty, so a perfect reifier moves the `interaction` row
//! by zero.
//!
//! The census in that brief was also wrong in both directions, and the
//! corrected one points somewhere else:
//!
//! * The `223 GIVE+MAKECASE` half counted `.in` scripts that *invoke*
//!   `cmd_give`/`cmd_refine`/`cmd_intro`/`cmd_make_case` (225 of them). But
//!   `give` returns "the very expression ... unchanged" — `give_gen`'s
//!   `mkNewTxt True` answers `Give_Paren`/`Give_NoParen`, the *literal user
//!   text*, needing no printer at all (65 of the 121 goldens with an
//!   `agda2-give-action` contain nothing else), and `refine`/`intro` print an
//!   abstract expression built from the user's own, via `abstractToConcrete`,
//!   not via `reify`. Only `Cmd_make_case` (`reify $ QNamed f cl`) and
//!   `Cmd_elaborate_give` (8 cases) genuinely reify.
//! * It missed the real consumer: **345 goldens carry a non-empty
//!   `*All Goals*` payload**, which is `?N : <reified type>` for every open
//!   goal and is printed by an ordinary `Cmd_load`. Folding in
//!   `*Goal type etc.*`, `*Normal Form*`, `*Inferred Type*`, `*Context*` and
//!   `*Constraints*` gives **410 of the 520 attempted cases**, not 325.
//!
//! # The asymmetry that actually blocks the row
//!
//! Upstream gives the same file two different answers, and this port gives it
//! one. Measured against `agda` 2.9.0 on a file whose only defect is a hole:
//!
//! ```text
//! agda File.agda                  -> exit 42, [UnsolvedInteractionMetas]
//! Cmd_load of the same File.agda  -> no error; (agda2-info-action
//!                                    "*All Goals*" "?0 : P x" nil)
//! ```
//!
//! That is not a quirk: `cmd_load'` is given `\_ -> interpret $ Cmd_metas
//! AsIs` for `Cmd_load` and `Imp.raiseNonFatalErrors` only for
//! `Cmd_load_no_metas`, so `UnsolvedInteractionMetas` is a *batch-driver*
//! error that `Cmd_load` never raises. `agda_driver`'s own `AfterLoad` table
//! already records this distinction; `agda-cli`'s loader then collapses it by
//! running the batch pipeline and inheriting its verdict.
//!
//! So the order of work is: give the interaction path an answer of its own —
//! "elaborated, with N open interaction points" — which must be a *distinct,
//! non-certifying* result, never a new way to reach `Verdict::Checked`; then
//! `AbstractToConcrete`; then `reify`. Whoever does the last step is held by
//! the four `RejGoal*` cases and the goal-text column in
//! `scripts/interaction-oracle.sh`, whose rule is that silence is always
//! allowed and a goal type differing from `agda`'s never is.

use agda_syntax::common::pretty::{
    braces, brackets, comma, empty, fsep, hang, hcat, hl_number, hl_symbol, hsep, mparens, nest,
    parens, punctuate, render, sep, text, vcat, Doc, Pretty,
};
use agda_syntax::common::{MetaId, Modality, NameKind, ProblemId};
use agda_syntax::fixity::Precedence;
use agda_syntax::literal::Literal;
use agda_syntax::position::Range;

use crate::free::{FlexRig, MetaSet, VarMap, VarOcc};
use crate::positivity::occurrence::{Node, Occurrence, OccursPath, OccursWhere, Step};
use crate::syntax_internal::{
    Blocked, Blocker, Elim, Level, QNameId, Sort, SortId, Term, TermId, Terms, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* The monad                                                                  */
/* -------------------------------------------------------------------------- */

/// `MonadPretty` (upstream `= MonadAbsToCon`): what a [`PrettyTCM`] instance
/// needs from the type checker.
///
/// Object-safe on purpose, so that [`PrettyTCM`] is too.
///
/// # Deviation from the Haskell original
///
/// Upstream's `MonadAbsToCon` is a superclass stack (`MonadTCEnv`,
/// `ReadTCState`, `MonadStConcreteNames`, `HasOptions`, `HasBuiltins`,
/// `MonadDebug`, `MonadInteractionPoints`, `MonadFresh NameId`). Almost none of
/// that is used by a `PrettyTCM` instance directly — it is used by
/// `abstractToConcrete`, one level down. These four methods are what the
/// instances themselves need. When `monad::base` lands, `TCM` implements this
/// trait and nothing here changes.
pub trait MonadPretty {
    /// The term arena, for resolving handles.
    fn terms(&self) -> &Terms;

    /// `asks envPrecedence`: the context precedence, which decides whether a
    /// printed form needs parentheses.
    fn precedence(&self) -> Precedence;

    /// `withContextPrecedence`: set the context precedence, returning the old
    /// one so the caller can restore it. See [`pretty_tcm_ctx`].
    fn set_precedence(&mut self, p: Precedence) -> Precedence;

    /// Render a name, with the highlighting aspect its definition calls for.
    ///
    /// Upstream is
    ///
    /// ```haskell
    /// prettyTCM x = do
    ///   nk <- getConstInfo' x <&> either (const Nothing) (Just . defnToNameKind . theDef)
    ///   fmap (flip P.definedAt (nameBindingSite x) . maybe id P.hlNameKind nk . P.pretty)
    ///        (abstractToConcrete_ x)
    /// ```
    ///
    /// which needs the signature and the abstract-to-concrete translation.
    /// Both are later waves, so this is a hook. The default renders the
    /// [`QNameId`]'s underlying `QName` with the plain [`Pretty`] instance and
    /// no highlighting — correct text, no aspect.
    fn pretty_qname(&self, q: QNameId) -> Doc {
        text(self.terms().qname(q).to_string())
    }

    /// The highlighting aspect for a name, from its `Defn`. `None` when the
    /// name is not in the signature.
    ///
    /// Split out from [`MonadPretty::pretty_qname`] so that an implementation
    /// can supply the aspect without reimplementing the rendering.
    fn name_kind(&self, _q: QNameId) -> Option<NameKind> {
        None
    }

    /// `prettyA <=< reify`: render internal syntax the way the *user* should
    /// see it.
    ///
    /// The eventual implementation reifies to abstract syntax, translates to
    /// concrete syntax and prints that, which is what turns `Var 0 []` into the
    /// name the user wrote and hides implicit arguments. Until
    /// `Syntax.Translation.InternalToAbstract` exists, the default is
    /// [`raw_term`]: a direct rendering of the internal term, de Bruijn indices
    /// and all.
    ///
    /// Overriding this one method is what upgrades every term-printing instance
    /// in this module at once.
    fn reify_term(&self, t: TermId) -> Doc {
        raw_term(self.terms(), t)
    }

    /// `prettyA <=< reify` at a [`Type`].
    fn reify_type(&self, t: Type) -> Doc {
        raw_type(self.terms(), t)
    }

    /// `getMetaNameSuggestion`: the user's name for a metavariable, if it has
    /// one. Upstream's `PrettyTCM MetaId` goes through `NamedMeta`.
    fn meta_name_suggestion(&self, _m: MetaId) -> Option<&str> {
        None
    }
}

/// A [`MonadPretty`] over nothing but an arena.
///
/// Exists so that this module is usable and testable before `TCM` does — every
/// default above applies, so the output is the raw internal syntax. Waves 1-4
/// should use `TCM` instead; this is for unit tests and `dump` tooling.
pub struct RawPretty<'a> {
    terms: &'a Terms,
    precedence: Precedence,
}

impl<'a> RawPretty<'a> {
    pub fn new(terms: &'a Terms) -> RawPretty<'a> {
        RawPretty {
            terms,
            precedence: Precedence::TopCtx,
        }
    }
}

impl MonadPretty for RawPretty<'_> {
    fn terms(&self) -> &Terms {
        self.terms
    }
    fn precedence(&self) -> Precedence {
        self.precedence.clone()
    }
    fn set_precedence(&mut self, p: Precedence) -> Precedence {
        std::mem::replace(&mut self.precedence, p)
    }
}

/* -------------------------------------------------------------------------- */
/* The class                                                                  */
/* -------------------------------------------------------------------------- */

/// `class PrettyTCM a`.
///
/// Object-safe: `errors` holds these behind a `Box<dyn PrettyTCM>` so that a
/// `TypeError` can carry a heterogeneous list of things to print.
pub trait PrettyTCM {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc;
}

/// `prettyTCMCtx p = withContextPrecedence p . prettyTCM`.
pub fn pretty_tcm_ctx<A: PrettyTCM + ?Sized>(m: &mut dyn MonadPretty, p: Precedence, a: &A) -> Doc {
    let old = m.set_precedence(p);
    let d = a.pretty_tcm(m);
    m.set_precedence(old);
    d
}

/// `prettyShow`, for a `PrettyTCM`: render to a `String`.
pub fn pretty_tcm_show<A: PrettyTCM + ?Sized>(m: &mut dyn MonadPretty, a: &A) -> String {
    render(&a.pretty_tcm(m))
}

/// `superscript`: render a number in Unicode superscript digits.
///
/// The one combinator from upstream's wrapper section that is not just an
/// applicative lift.
pub fn superscript(mut k: u32) -> Doc {
    const DIGITS: [&str; 10] = ["⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"];
    let mut rev = Vec::new();
    loop {
        rev.push(DIGITS[(k % 10) as usize]);
        k /= 10;
        if k == 0 {
            break;
        }
    }
    rev.reverse();
    text(rev.concat())
}

/* -------------------------------------------------------------------------- */
/* Blanket instances                                                          */
/* -------------------------------------------------------------------------- */

impl<A: PrettyTCM + ?Sized> PrettyTCM for &A {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        (**self).pretty_tcm(m)
    }
}

impl<A: PrettyTCM + ?Sized> PrettyTCM for Box<A> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        (**self).pretty_tcm(m)
    }
}

/// `prettyTCM = maybe empty prettyTCM`.
impl<A: PrettyTCM> PrettyTCM for Option<A> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        match self {
            None => empty(),
            Some(a) => a.pretty_tcm(m),
        }
    }
}

/// `prettyTCM = prettyList . map prettyTCM`, i.e. bracketed and
/// comma-separated.
impl<A: PrettyTCM> PrettyTCM for [A] {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        brackets(pretty_tcm_list_(m, self))
    }
}

impl<A: PrettyTCM> PrettyTCM for Vec<A> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        self.as_slice().pretty_tcm(m)
    }
}

/// `prettyList_`: `prettyList` without the brackets.
pub fn pretty_tcm_list_<A: PrettyTCM>(m: &mut dyn MonadPretty, xs: &[A]) -> Doc {
    let ds: Vec<Doc> = xs.iter().map(|x| x.pretty_tcm(m)).collect();
    fsep(punctuate(comma(), ds))
}

impl<A: PrettyTCM, B: PrettyTCM> PrettyTCM for (A, B) {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let a = self.0.pretty_tcm(m);
        let b = self.1.pretty_tcm(m);
        parens(a.beside(comma()).beside(b))
    }
}

impl<A: PrettyTCM, B: PrettyTCM, C: PrettyTCM> PrettyTCM for (A, B, C) {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let a = self.0.pretty_tcm(m);
        let b = self.1.pretty_tcm(m);
        let c = self.2.pretty_tcm(m);
        parens(a.beside(comma()).beside(b).beside(comma()).beside(c))
    }
}

/* -------------------------------------------------------------------------- */
/* Instances that are just `Pretty`                                           */
/* -------------------------------------------------------------------------- */

/// `instance PrettyTCM X where prettyTCM = pretty`, for everything that needs
/// no context at all.
macro_rules! pretty_tcm_via_pretty {
    ($($t:ty),* $(,)?) => {
        $(
            impl PrettyTCM for $t {
                fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
                    Pretty::pretty(self)
                }
            }
        )*
    };
}

pretty_tcm_via_pretty! {
    bool,
    // `Literal` is handled separately, below.
    Range,
    Modality,
    Occurrence,
    agda_syntax::common::Relevance,
    agda_syntax::common::Quantity,
    agda_syntax::common::Cohesion,
    agda_syntax::common::PolarityModality,
    agda_syntax::common::ModalPolarity,
}

/// `instance PrettyTCM Literal where prettyTCM = pretty`.
///
/// `agda_syntax::literal::Literal` has a `Display` impl but not yet a `Pretty`
/// one; `Display` is what `Pretty` will delegate to, so this goes through it.
/// Switch to `Pretty::pretty` when that instance lands — the output is the
/// same.
impl PrettyTCM for Literal {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        text(self.to_string())
    }
}

/// `instance {-# OVERLAPPING #-} PrettyTCM String where prettyTCM = text`.
///
/// Note that this is *not* `pretty`: `Pretty String` quotes and escapes, and
/// upstream deliberately overlaps it so that a message fragment is inserted
/// verbatim.
impl PrettyTCM for str {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        text(self)
    }
}

impl PrettyTCM for String {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        text(self)
    }
}

/// `instance PrettyTCM Nat`.
impl PrettyTCM for u32 {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        hl_number(text(self.to_string()))
    }
}

impl PrettyTCM for usize {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        hl_number(text(self.to_string()))
    }
}

impl PrettyTCM for ProblemId {
    fn pretty_tcm(&self, _m: &mut dyn MonadPretty) -> Doc {
        text(format!("{}", self.0))
    }
}

/* -------------------------------------------------------------------------- */
/* Names and metas                                                            */
/* -------------------------------------------------------------------------- */

/// Upstream's `PrettyTCM QName`, which highlights the name according to its
/// `Defn`. Routed through [`MonadPretty::pretty_qname`] because the signature
/// is not a Wave 0 dependency.
impl PrettyTCM for QNameId {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let d = m.pretty_qname(*self);
        match m.name_kind(*self) {
            Some(k) => agda_syntax::common::pretty::hl_name_kind(k, d),
            None => d,
        }
    }
}

/// Upstream's `PrettyTCM MetaId` goes via `NamedMeta` to get the user's name
/// suggestion and to qualify the meta by its module when it is not the current
/// one. The module qualification needs `stTopLevelModuleNames`, so it is
/// deferred; the name suggestion is a [`MonadPretty`] hook.
impl PrettyTCM for MetaId {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        // `case s of { "" -> "_" ; "_" -> "_" ; s -> "_" ++ s ++ "_" }`
        let middle = match m.meta_name_suggestion(*self) {
            None | Some("") | Some("_") => "_".to_string(),
            Some(s) => format!("_{s}_"),
        };
        text(middle).beside(text(self.id.to_string()))
    }
}

/* -------------------------------------------------------------------------- */
/* Internal syntax                                                            */
/* -------------------------------------------------------------------------- */

/// `prettyTCM = prettyA <=< reify`.
impl PrettyTCM for TermId {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        m.reify_term(*self)
    }
}

/// `prettyTCM = prettyA <=< reify`.
impl PrettyTCM for Type {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        m.reify_type(*self)
    }
}

/// `prettyTCM = prettyA <=< reify`.
impl PrettyTCM for SortId {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        raw_sort(m.terms(), *self)
    }
}

/// ```haskell
/// prettyTCM (IApply x y v) = "I$" <+> prettyTCM v
/// prettyTCM (Apply v)      = "$"  <+> prettyTCM v
/// prettyTCM (Proj _ f)     = "."  <>  prettyTCM f
/// ```
impl PrettyTCM for Elim {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        match *self {
            Elim::IApply(_, _, v) => text("I$").beside_sp(m.reify_term(v)),
            Elim::Apply(_, v) => text("$").beside_sp(m.reify_term(v)),
            Elim::Proj(_, f) => text(".").beside(f.pretty_tcm(m)),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Blocking                                                                   */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// prettyTCM (UnblockOnAll us)    = "all" <> parens (fsep (punctuate "," ...))
/// prettyTCM (UnblockOnAny us)    = "any" <> parens ...
/// prettyTCM (UnblockOnMeta m)    = prettyTCM m
/// prettyTCM (UnblockOnProblem p) = "problem" <+> pretty p
/// prettyTCM (UnblockOnDef q)     = "definition" <+> pretty q
/// ```
impl PrettyTCM for Blocker {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let set = |m: &mut dyn MonadPretty, kw: &str, bs: &crate::syntax_internal::BlockerSet| {
            let ds: Vec<Doc> = bs.iter().map(|b| b.pretty_tcm(m)).collect();
            text(kw).beside(parens(fsep(punctuate(text(","), ds))))
        };
        match self {
            Blocker::UnblockOnAll(us) => set(m, "all", us),
            Blocker::UnblockOnAny(us) => set(m, "any", us),
            Blocker::UnblockOnMeta(x) => x.pretty_tcm(m),
            Blocker::UnblockOnProblem(p) => text("problem").beside_sp(p.pretty_tcm(m)),
            Blocker::UnblockOnDef(q) => text("definition").beside_sp(q.pretty_tcm(m)),
        }
    }
}

/// ```haskell
/// prettyTCM (Blocked x a)    = ("[" <+> prettyTCM a <+> "]") <> text (prettyShow x)
/// prettyTCM (NotBlocked _ x) = prettyTCM x
/// ```
///
/// # Deviation from the Haskell original
///
/// Upstream renders the blocker with `prettyShow`, i.e. the plain
/// `Pretty Blocker` instance from `Agda.Syntax.Internal.Blockers`, not with
/// `prettyTCM`. [`Blocker`] has no `Pretty` impl here (it holds [`QNameId`]s
/// and [`MetaId`]s, which cannot be rendered without the arena), so this goes
/// through `PrettyTCM` instead. The two renderings differ: `prettyShow` shows
/// the raw constructor names, `prettyTCM` the `all(..)`/`any(..)` form above.
/// The latter is the better message; if byte-for-byte parity on this
/// particular debug string ever matters, add a `Pretty` impl next to
/// [`Blocker`] and switch this line.
impl<A: PrettyTCM> PrettyTCM for Blocked<A> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        match self {
            Blocked::Blocked(x, a) => {
                let inner = text("[").beside_sp(a.pretty_tcm(m)).beside_sp(text("]"));
                let b = x.pretty_tcm(m);
                inner.beside(b)
            }
            Blocked::NotBlocked(_, x) => x.pretty_tcm(m),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Free-variable information                                                  */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// prettyTCM = \case
///   Flexible a    -> "FL" <> parens (prettyTCM a)
///   WeaklyRigid   -> "WR"
///   StronglyRigid -> "SR"
///   Unguarded     -> empty
/// ```
impl PrettyTCM for FlexRig<MetaSet> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        match self {
            FlexRig::Flexible(a) => text("FL").beside(parens(a.pretty_tcm(m))),
            FlexRig::WeaklyRigid => text("WR"),
            FlexRig::StronglyRigid => text("SR"),
            FlexRig::Unguarded => empty(),
        }
    }
}

/// `prettyTCM (VarOcc a b) = prettyTCM a <+> pretty b`.
impl PrettyTCM for VarOcc<MetaSet> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        self.flex_rig
            .pretty_tcm(m)
            .beside_sp(Pretty::pretty(&self.modality))
    }
}

/// `pretty = pretty . Set.fromList . HashSet.toList . theMetaSet`, i.e. a
/// brace-delimited set in ascending order.
impl PrettyTCM for MetaSet {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let ds: Vec<Doc> = self.iter().map(|x| x.pretty_tcm(m)).collect();
        braces(fsep(punctuate(comma(), ds)))
    }
}

/// ```haskell
/// prettyTCM (VarMap vars) = "VarMap" <> braces (sep (punctuate comma
///   [ hang (prettyTCM (var k) <+> "=") 2 (prettyTCM v) | (k, v) <- toList vars ]))
/// ```
impl PrettyTCM for VarMap<MetaSet> {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let ds: Vec<Doc> = self
            .iter()
            .map(|(k, v)| {
                let lhs = k.pretty_tcm(m).beside_sp(text("="));
                hang(lhs, 2, v.pretty_tcm(m))
            })
            .collect();
        text("VarMap").beside(braces(sep(punctuate(comma(), ds))))
    }
}

/* -------------------------------------------------------------------------- */
/* Positivity                                                                 */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// pretty = \case
///   DefNode q   -> pretty q
///   ArgNode q i -> pretty q <> text ("." ++ show i)
/// ```
///
/// A `PrettyTCM` instance rather than a `Pretty` one, because a [`QNameId`]
/// cannot be rendered without the arena.
impl PrettyTCM for Node {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        match *self {
            Node::DefNode(q) => q.pretty_tcm(m),
            Node::ArgNode(q, i) => q.pretty_tcm(m).beside(text(format!(".{i}"))),
        }
    }
}

/// Upstream's `Show OccursPath`, which is also its `Pretty`: the steps
/// root-first, each prefixed with a space.
impl PrettyTCM for OccursPath {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        hcat(self.steps().into_iter().map(|s| s.pretty_tcm(m)))
    }
}

impl PrettyTCM for Step {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        let q = |m: &mut dyn MonadPretty, kw: &str, q: QNameId| {
            text(format!(" {kw} ")).beside(q.pretty_tcm(m))
        };
        match *self {
            Step::LeftOfArrow => text(" InLeftOfArrow"),
            Step::DefArg(n, i) => q(m, "InDefArg", n).beside(text(format!(" {i}"))),
            Step::MutDefArg(n, i) => q(m, "InMutDefArg", n).beside(text(format!(" {i}"))),
            Step::UnderInf => text(" InUnderInf"),
            Step::VarArg(i, o) => text(format!(" InVarArg {i} ")).beside(Pretty::pretty(&o)),
            Step::MetaArg => text(" InMetaArg"),
            Step::ConArgType(n) => q(m, "InConArgType", n),
            Step::IndArgType(n) => q(m, "InIndArgType", n),
            Step::ConEndpoint(n) => q(m, "InConEndpoint", n),
            Step::InClause(i) => text(format!(" InClause {i}")),
            Step::Matched => text(" Matched"),
            Step::InIndex => text(" InIndex"),
            Step::InSort => text(" InSort"),
            Step::InDefOf(n) => q(m, "InDefOf", n),
        }
    }
}

/// `pretty (OccursWhere x y) = "OccursWhere" <+> pretty x <+> pretty y`.
impl PrettyTCM for OccursWhere {
    fn pretty_tcm(&self, m: &mut dyn MonadPretty) -> Doc {
        text("OccursWhere")
            .beside_sp(Pretty::pretty(&self.range))
            .beside_sp(self.path.pretty_tcm(m))
    }
}

/* -------------------------------------------------------------------------- */
/* Raw internal syntax: the placeholder for `reify`                           */
/* -------------------------------------------------------------------------- */

/// Render internal syntax directly, with no reification.
///
/// **This is a debugging renderer, not a user-facing one.** It prints de Bruijn
/// indices, arena handles for constructors and literals, and every implicit
/// argument. It exists so that `MonadPretty`'s defaults produce *something* for
/// every term, which is what lets Waves 1-4 build error messages before
/// `Syntax.Translation.InternalToAbstract` exists ("everything constructs
/// errors; stub it early or every wave blocks on it").
///
/// It is close to upstream's own `Pretty Term` instance in
/// `Agda.Syntax.Internal`, which serves exactly the same purpose there.
pub fn raw_term(terms: &Terms, t: TermId) -> Doc {
    raw_term_prec(terms, t, 0)
}

fn tier_of(scratch: bool) -> Tier {
    if scratch {
        Tier::Scratch
    } else {
        Tier::Persistent
    }
}

fn raw_term_prec(terms: &Terms, t: TermId, p: i32) -> Doc {
    let tier = tier_of(t.is_scratch());
    let app = |head: Doc, es: crate::syntax_internal::Elims| {
        let spine = terms.elims(tier, es);
        if spine.is_empty() {
            head
        } else {
            mparens(
                p > 9,
                hsep(std::iter::once(head).chain(spine.iter().map(|e| raw_elim(terms, *e)))),
            )
        }
    };
    match terms.term(t) {
        Term::Var(n, es) => app(text(format!("@{n}")), es),
        Term::Def(f, es) => app(text(terms.qname(f).to_string()), es),
        Term::Con(c, _, es) => app(text(terms.qname(terms.con_head(c).name).to_string()), es),
        Term::MetaV(x, es) => app(text(format!("_{}", x.id)), es),
        Term::Lit(l) => text(terms.literal(l).to_string()),
        Term::Lam(_, b) => mparens(
            p > 0,
            hsep([
                hl_symbol(text("\\")),
                text(binder_name(b.name)),
                hl_symbol(text("->")),
                raw_term_prec(terms, b.body, 0),
            ]),
        ),
        Term::Pi(d, b) => {
            let dom = terms.dom(d);
            let dom_doc = match dom.sort {
                Some(s) => raw_type(
                    terms,
                    Type {
                        sort: s,
                        term: dom.value,
                    },
                ),
                None => raw_term_prec(terms, dom.value, 0),
            };
            mparens(
                p > 0,
                hsep([
                    parens(hsep([
                        text(binder_name(b.name)),
                        hl_symbol(text(":")),
                        dom_doc,
                    ])),
                    hl_symbol(text("->")),
                    raw_type(terms, b.body),
                ]),
            )
        }
        Term::Sort(s) => raw_sort(terms, s),
        Term::Level(l) => raw_level(terms, l),
        Term::DontCare(t) => text(".").beside(parens(raw_term_prec(terms, t, 0))),
        Term::Dummy(k, es) => app(text(&format!("<dummy {k:?}>")), es),
    }
}

/// A binder's name.
///
/// `Symbol`'s `Display` resolves through the global interner, which panics on a
/// symbol that never came from `agda_utils::intern` — so this is safe for any
/// name that came out of the parser, but not for one fabricated by
/// `Symbol::from_index` in a test. **Interface request**: a
/// `agda_utils::interner::try_resolve(Symbol) -> Option<&str>` would let this
/// degrade to the raw index instead, which is what a debug renderer wants.
fn binder_name(s: agda_utils::Symbol) -> String {
    s.to_string()
}

fn raw_elim(terms: &Terms, e: Elim) -> Doc {
    match e {
        Elim::Apply(_, t) => raw_term_prec(terms, t, 10),
        Elim::Proj(_, f) => text(".").beside(text(terms.qname(f).to_string())),
        Elim::IApply(_, _, r) => raw_term_prec(terms, r, 10),
    }
}

/// [`raw_term`] at a [`Type`]: the term, with its sort as a comment-like
/// annotation only when it is not obvious.
pub fn raw_type(terms: &Terms, t: Type) -> Doc {
    raw_term_prec(terms, t.term, 0)
}

/// [`raw_term`] at a [`SortId`].
pub fn raw_sort(terms: &Terms, s: SortId) -> Doc {
    let tier = tier_of(s.is_scratch());
    match terms.sort(s) {
        Sort::Univ(u, l) => hsep([text(univ_name(u)), raw_level(terms, l)]),
        Sort::Inf(u, n) => {
            let base = text(format!("{}ω", univ_name(u)));
            if n == 0 {
                base
            } else {
                base.beside(superscript(n))
            }
        }
        Sort::SizeUniv => text("SizeUniv"),
        Sort::LockUniv => text("LockUniv"),
        Sort::LevelUniv => text("LevelUniv"),
        Sort::IntervalUniv => text("IntervalUniv"),
        Sort::PiSort(d, s1, cod) => hsep([
            text("<piSort"),
            raw_term_prec(terms, terms.dom(d).value, 1),
            raw_sort(terms, s1),
            text(format!("({:?} {} ->", cod.kind, binder_name(cod.name))),
            raw_sort(terms, cod.body),
            text(")>"),
        ]),
        Sort::FunSort(a, b) => hsep([
            text("<funSort"),
            raw_sort(terms, a),
            raw_sort(terms, b),
            text(">"),
        ]),
        Sort::UnivSort(a) => hsep([text("<univSort"), raw_sort(terms, a), text(">")]),
        Sort::MetaS(x, es) => {
            let spine = terms.elims(tier, es);
            hsep(
                std::iter::once(text(format!("_{}", x.id)))
                    .chain(spine.iter().map(|e| raw_elim(terms, *e))),
            )
        }
        Sort::DefS(q, es) => {
            let spine = terms.elims(tier, es);
            hsep(
                std::iter::once(text(terms.qname(q).to_string()))
                    .chain(spine.iter().map(|e| raw_elim(terms, *e))),
            )
        }
        Sort::DummyS(_) => text("<dummySort>"),
    }
}

fn univ_name(u: crate::syntax_internal::Univ) -> &'static str {
    use crate::syntax_internal::Univ;
    match u {
        Univ::UProp => "Prop",
        Univ::UType => "Set",
        Univ::USSet => "SSet",
    }
}

/// [`raw_term`] at a [`LevelId`].
pub fn raw_level(terms: &Terms, l: crate::syntax_internal::LevelId) -> Doc {
    let tier = tier_of(l.is_scratch());
    let Level { constant, plus } = terms.level(l);
    let summands: Vec<Doc> = terms
        .plus(tier, plus)
        .iter()
        .map(|p| {
            if p.n == 0 {
                raw_term_prec(terms, p.atom, 10)
            } else {
                hsep([
                    raw_term_prec(terms, p.atom, 10),
                    text("+"),
                    text(p.n.to_string()),
                ])
            }
        })
        .collect();
    if summands.is_empty() {
        text(constant.to_string())
    } else if constant == 0 && summands.len() == 1 {
        summands.into_iter().next().unwrap()
    } else {
        let all: Vec<Doc> = std::iter::once(text(constant.to_string()))
            .chain(summands)
            .collect();
        parens(hsep(punctuate(text(" ⊔"), all)))
    }
}

/// A whole `Terms` arena, for `--dump-arena`-style debugging. Not upstream;
/// there is no `PrettyTCM Terms` because upstream has no arena.
pub fn dump_terms(terms: &Terms, ts: &[TermId]) -> Doc {
    vcat(
        ts.iter()
            .map(|t| hsep([text(format!("{}:", t.raw())), nest(2, raw_term(terms, *t))])),
    )
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax_internal::{Abs, Terms};
    use agda_syntax::common::{default_arg_info, ProjOrigin};

    fn show(m: &mut dyn MonadPretty, a: &impl PrettyTCM) -> String {
        render(&a.pretty_tcm(m))
    }

    #[test]
    fn superscript_digits() {
        assert_eq!(render(&superscript(0)), "⁰");
        assert_eq!(render(&superscript(7)), "⁷");
        assert_eq!(render(&superscript(10)), "¹⁰");
        assert_eq!(render(&superscript(1234)), "¹²³⁴");
    }

    #[test]
    fn strings_are_inserted_verbatim_not_quoted() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        // Upstream's `{-# OVERLAPPING #-} PrettyTCM String` is `text`, not
        // `pretty`: a message fragment must not come out quoted.
        assert_eq!(show(&mut m, &"not blocked".to_string()), "not blocked");
        assert_eq!(show(&mut m, &true), "true");
    }

    #[test]
    fn lists_options_and_tuples() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        assert_eq!(show(&mut m, &vec![1u32, 2, 3]), "[1, 2, 3]");
        assert_eq!(show(&mut m, &Vec::<u32>::new()), "[]");
        assert_eq!(show(&mut m, &Some(7u32)), "7");
        assert_eq!(show(&mut m, &None::<u32>), "");
        assert_eq!(show(&mut m, &(1u32, 2u32)), "(1,2)");
        assert_eq!(show(&mut m, &(1u32, 2u32, 3u32)), "(1,2,3)");
    }

    #[test]
    fn precedence_is_saved_and_restored() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        assert!(matches!(m.precedence(), Precedence::TopCtx));
        let d = pretty_tcm_ctx(&mut m, Precedence::ARGUMENT_CTX, &1u32);
        assert_eq!(render(&d), "1");
        assert!(
            matches!(m.precedence(), Precedence::TopCtx),
            "prettyTCMCtx must not leak the precedence it set"
        );
    }

    #[test]
    fn blockers_print_as_upstream() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        let meta = |n: u64| MetaId::new(n, Default::default());

        assert_eq!(show(&mut m, &Blocker::UnblockOnMeta(meta(3))), "_3");
        assert_eq!(
            show(&mut m, &Blocker::UnblockOnProblem(ProblemId(5))),
            "problem 5"
        );
        // The empty `all`/`any` — i.e. `alwaysUnblock`/`neverUnblock`.
        assert_eq!(show(&mut m, &Blocker::always()), "all()");
        assert_eq!(show(&mut m, &Blocker::never()), "any()");
        let b = Blocker::all([
            Blocker::UnblockOnMeta(meta(1)),
            Blocker::UnblockOnMeta(meta(2)),
        ]);
        assert_eq!(show(&mut m, &b), "all(_1, _2)");
    }

    #[test]
    fn blocked_wraps_its_payload() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        let meta = |n: u64| MetaId::new(n, Default::default());
        assert_eq!(
            show(&mut m, &Blocked::NotBlocked(Default::default(), 7u32)),
            "7"
        );
        assert_eq!(
            show(&mut m, &Blocked::on_meta(meta(1), 7u32)),
            "[ 7 ]_1",
            "upstream's `(\"[\" <+> a <+> \"]\") <> blocker`"
        );
    }

    #[test]
    fn meta_name_suggestions() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        // The default `MonadPretty` has no suggestions, so `_` + the number.
        assert_eq!(show(&mut m, &MetaId::new(42, Default::default())), "_42");
    }

    /// The suggestion hook is what a real `TCM` overrides; check the three
    /// cases of upstream's `NamedMeta` rendering.
    #[test]
    fn meta_name_suggestion_hook() {
        struct Suggesting<'a>(RawPretty<'a>, &'static str);
        impl MonadPretty for Suggesting<'_> {
            fn terms(&self) -> &Terms {
                self.0.terms()
            }
            fn precedence(&self) -> Precedence {
                self.0.precedence()
            }
            fn set_precedence(&mut self, p: Precedence) -> Precedence {
                self.0.set_precedence(p)
            }
            fn meta_name_suggestion(&self, _m: MetaId) -> Option<&str> {
                Some(self.1)
            }
        }
        let a = Terms::new();
        let id = MetaId::new(9, Default::default());
        for (sugg, want) in [("", "_9"), ("_", "_9"), ("xs", "_xs_9")] {
            let mut m = Suggesting(RawPretty::new(&a), sugg);
            assert_eq!(render(&id.pretty_tcm(&mut m)), want, "suggestion {sugg:?}");
        }
    }

    #[test]
    fn free_variable_information() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        let meta = |n: u64| MetaId::new(n, Default::default());

        assert_eq!(show(&mut m, &FlexRig::<MetaSet>::WeaklyRigid), "WR");
        assert_eq!(show(&mut m, &FlexRig::<MetaSet>::StronglyRigid), "SR");
        assert_eq!(
            show(&mut m, &FlexRig::<MetaSet>::Unguarded),
            "",
            "Unguarded prints as nothing, as upstream"
        );
        assert_eq!(
            show(&mut m, &FlexRig::Flexible(MetaSet::singleton(meta(1)))),
            "FL({_1})"
        );
        assert_eq!(show(&mut m, &MetaSet::empty()), "{}");
        assert_eq!(
            show(&mut m, &MetaSet::from_iter([meta(2), meta(1)])),
            "{_1, _2}",
            "ascending order, as upstream's `Set.fromList`"
        );

        let mut vm = VarMap::<MetaSet>::new();
        vm.insert_with_add(0, VarOcc::one());
        assert!(show(&mut m, &vm).starts_with("VarMap{"));
    }

    #[test]
    fn occurrences_and_paths() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        assert_eq!(show(&mut m, &Occurrence::StrictPos), "++");
        assert_eq!(show(&mut m, &Occurrence::Unused), "_");
        // The path renders root-first, each step space-prefixed.
        let p = OccursPath::LeftOfArrow(Box::new(OccursPath::Matched(Box::new(OccursPath::Root))));
        assert_eq!(show(&mut m, &p), " Matched InLeftOfArrow");
        assert_eq!(show(&mut m, &OccursPath::Root), "");
        let w = OccursWhere::new(Range::default(), p);
        assert!(show(&mut m, &w).starts_with("OccursWhere"));
    }

    /* -- The raw renderer ------------------------------------------------ */

    #[test]
    fn raw_terms_print_de_bruijn_indices() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let v3 = a.var(Tier::Persistent, 3, &[]);
        assert_eq!(render(&raw_term(&a, v0)), "@0");
        assert_eq!(render(&raw_term(&a, v3)), "@3");

        // A lambda, which is where the placeholder renderer is most obviously
        // not user-facing: the binder name is a raw symbol index.
        // A real interned symbol: `binder_name` resolves through the global
        // interner, so a fabricated `Symbol::from_index` would panic.
        let sym = agda_utils::intern("x");
        let lam = a.lam(Tier::Persistent, ai, Abs::abs(sym, v0));
        let s = render(&raw_term(&a, lam));
        assert!(s.starts_with('\\') && s.ends_with("-> @0"), "got {s:?}");

        // And through the `PrettyTCM` instance, which is what error messages
        // will call.
        let mut m = RawPretty::new(&a);
        assert_eq!(show(&mut m, &v3), "@3");
    }

    #[test]
    fn raw_eliminations() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let mut m = RawPretty::new(&a);
        assert_eq!(show(&mut m, &Elim::Apply(ai, v0)), "$ @0");
        assert_eq!(show(&mut m, &Elim::IApply(v0, v0, v0)), "I$ @0");
        // `Proj` needs a name in the arena, so it is exercised where one is.
        let _ = ProjOrigin::ProjPrefix;
    }

    #[test]
    fn dump_is_one_term_per_line() {
        let mut a = Terms::new();
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let v1 = a.var(Tier::Persistent, 1, &[]);
        let s = render(&dump_terms(&a, &[v0, v1]));
        assert_eq!(s.lines().count(), 2);
        assert!(s.contains("@0") && s.contains("@1"));
    }

    /// `PrettyTCM` must stay object-safe: `errors` will hold these in a
    /// `Vec<Box<dyn PrettyTCM>>`.
    #[test]
    fn pretty_tcm_is_object_safe() {
        let a = Terms::new();
        let mut m = RawPretty::new(&a);
        let xs: Vec<Box<dyn PrettyTCM>> = vec![
            Box::new("cannot unify".to_string()),
            Box::new(7u32),
            Box::new(Occurrence::Mixed),
        ];
        let rendered: Vec<String> = xs.iter().map(|x| render(&x.pretty_tcm(&mut m))).collect();
        assert_eq!(rendered, vec!["cannot unify", "7", "*"]);
    }
}
