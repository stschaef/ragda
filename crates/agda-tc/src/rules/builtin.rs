//! `Agda.TypeChecking.Rules.Builtin`: what a `{-# BUILTIN … #-}` pragma does.
//!
//! [`crate::monad::builtin`] ports the *table* — the `TCState` map, its
//! accessors and the registries derived from it.  This module ports the half
//! that decides **what a pragma is allowed to bind**: the `coreBuiltins`
//! descriptor table, and the three entry points `Rules/Decl.hs`'s
//! `checkPragma` calls.
//!
//! | upstream | here |
//! |---|---|
//! | `BuiltinSort` (from `Monad/Base.hs`) | [`BuiltinSort`] |
//! | `BuiltinDescriptor`, `BuiltinInfo` | [`BuiltinDescriptor`] |
//! | `coreBuiltins`, `findBuiltinInfo` | [`find_builtin_info`] |
//! | `bindBuiltin` | [`bind_builtin`] |
//! | `bindBuiltinNoDef` | [`bind_builtin_no_def`] |
//! | `bindBuiltinInfo` | [`bind_builtin_info`] |
//! | `bindBuiltinEquality`, `inductiveCheck` | [`bind_builtin_equality`], [`inductive_check`] |
//! | `bindBuiltinData`, `bindBuiltinUnit` | [`bind_builtin_data`], [`bind_builtin_unit`] |
//! | `verifyPlus`, `verifyMinus`, … | [`verify_plus`], [`verify_minus`], … |
//! | `isUntypedBuiltin`, `bindUntypedBuiltin` | [`is_untyped_builtin`], [`bind_untyped_builtin`] |
//! | `builtinKindOfName` | [`builtin_kind_of_name`] |
//! | `bindPostulatedName` | **not here**; see below |
//!
//! # The table is partial, and that is the design
//!
//! Upstream's `coreBuiltins` has ~200 entries.  [`find_builtin_info`] answers
//! for a deliberately small subset and returns `None` for the rest, which
//! [`bind_builtin`] turns into a [`TCErr::NotImplemented`] naming the builtin.
//!
//! **This is not laziness, it is the only safe shape.**  A builtin bound to
//! the wrong thing is a soundness bug rather than a missing feature:
//! `LEVELMAX` bound to a function that is not `_⊔_` makes universe checking
//! wrong in every module that imports `Agda.Primitive`, silently, and every
//! subsequent accept is worthless.  So an entry is added only when
//!
//! 1. its **type** can be built exactly as upstream builds it, and
//! 2. [`bind_builtin_info`] can **check the given name against that type**
//!    before binding it.
//!
//! Point 2 is why `bind_builtin` never binds on a name alone: upstream's
//! `bindBuiltinInfo` runs `checkExpr e t` first, and a port that skipped it
//! would accept `{-# BUILTIN LEVELMAX f #-}` for any two-argument `f`.
//!
//! # What is deliberately absent
//!
//! * **`bindPostulatedName`.**  Upstream uses it only from
//!   `Rules/Builtin/Coinduction.hs` (`bindBuiltinInf`/`Sharp`/`Flat`) and from
//!   the `SIZE` family's hooks.  Both of those call chains are unported, so a
//!   `bindPostulatedName` here would have no caller; it lands with its
//!   callers.
//! * **`BuiltinPrim`'s implementation.**  `TypeChecking/Primitive.hs`'s
//!   `primitiveFunctions` table is unported, so [`find_builtin_info`] carries
//!   a `Prim` entry only where the primitive's *type* is transcribed here
//!   verbatim from `Primitive.hs`.  `PrimFun` in this port carries no
//!   implementation either (see `monad/builtin.rs`'s deviation note), so the
//!   name, the type and the verification hook are all the table holds.
//!
//!   **What the constant reduces by does not change.**  Upstream's arm
//!   rewrites the `Definition` to a `Primitive` *keeping its `defClauses` and
//!   `defCompiled`*, and so does this one — so `_+_` goes on reducing by the
//!   case tree `check_fun_def` compiled from its source clauses, which is the
//!   only implementation either build has here.  That the source definition
//!   agrees with the primitive is not assumed: it is what
//!   [`verify_plus`] and its six siblings have just *checked*, equation by
//!   equation, which is exactly why an entry without its hook does not go in
//!   the table.
//!
//!   Two consequences worth stating.  A `Defn::Primitive` is not gated on
//!   `funTerminates` by `reduce::may_unfold`, so the rewrite makes `_+_`
//!   unfold under `AllowedReductions` that would have blocked it as a
//!   `Function`; that is upstream's behaviour too.  And `agda-cli`'s coverage
//!   audit refuses "a primitive with clauses" outright, so a module that binds
//!   one cannot certify — an over-report (the clauses *were* coverage-checked,
//!   as a `Function`, before the pragma ran), and the honest direction.
//! * **`LIST`, `NIL`, `CONS` — withheld, then enabled.**  The three entries
//!   ([`t_nil`], [`t_cons`], and a one-line `D::Data` row) were written and
//!   correct, and were deliberately kept out of [`find_builtin_info`] because
//!   *binding* them failed: `bindBuiltinData` binds `_∷_` by checking it
//!   against `hPi "A" tset (tv0 --> el (list v0) --> el (list v0))`, i.e. an
//!   eta-contracted constructor against a function type, and this build could
//!   not do that.  Reduced, with no builtin machinery involved:
//!
//!   ```agda
//!   data List (A : Set) : Set where
//!     []   : List A
//!     _::_ : (x : A) (xs : List A) → List A
//!   f : {A : Set} → A → List A → List A
//!   f = _::_          -- was [UnequalTerms]: @0 vs @1
//!   ```
//!
//!   Shipping the rows while that failed would have turned a conversion gap
//!   into a **wrong rejection of a correct `{-# BUILTIN LIST #-}`**, which is
//!   worse than the honest `NotImplemented`.
//!
//!   The cause was `absBody`.  `conversion`'s `equalFun` read the codomain of
//!   a `Pi` with `unAbs` rather than `absBody`, so a `NoAbs` body — which
//!   lives in the *outer* context — was compared under the binder without
//!   being raised.  `(x : A) (xs : List A) → List A` is an `A.Pi` and becomes
//!   `Abs`; the ascribed `A → List A → List A` is an `A.Fun` and becomes
//!   `NoAbs`; the two compared `@0` against `@1`.  Writing the constructor
//!   without binder names made both sides `NoAbs` and the same file checked,
//!   which is why the symptom looked like it was about constructors.  See
//!   [`crate::conversion::open_abs_type`].  The rows are now live and nothing
//!   else had to change, exactly as this note predicted.
//! * **`requireCubical`.**  `INTERVALUNIV`, `INTERVAL`, `SUB`, `PATH`… all
//!   gate on `optCubical`, which `agda-tc` does not see.  Binding them without
//!   the gate would accept cubical programs under `--without-K`, so they are
//!   refused.
//! * **`verifyPath`, `builtinPathPHook`, `addHaskellPragma`,
//!   `setConstTranspAxiom`, `builtinSizeHook`.**  The first two belong to
//!   builtins this table does not carry.  `addHaskellPragma` only affects
//!   compilation, which this build does not do.  `setConstTranspAxiom` writes
//!   `Axiom{ axiomConstTransp = True }`, and **is ported**: an earlier note
//!   here called the field write-only because `grep axiomConstTransp` finds
//!   no reader, but the reader matches it positionally --
//!   `Axiom constTransp | constTransp, [] <- es, DoTransp <- cmd` in
//!   `primTransHComp` (`Primitive/Cubical.hs:580`) -- and makes `transp` over
//!   `Level`, `Char`, `String`, `Float` and `Word64` the identity at every
//!   `φ`.  `builtinSizeHook` is a no-op off `sizeBuiltins`, and no builtin
//!   this table carries is in that list.  (`inductiveCheck`, `checkBuiltinBool` and
//!   the seven `verify*` hooks *are* ported — they guard builtins that are
//!   carried, and a carried builtin without its guard is the wrong accept this
//!   module exists to prevent.)
//!
//! # Deviation from the Haskell original
//!
//! * **`BuiltinDescriptor` holds an `fn` pointer, not a `TCM Type`.**  Upstream
//!   stores a computation because its table is a CAF of `TCM` actions; Rust has
//!   no such thing, and a `fn(&mut Tc) -> TCM<Type>` is the same value with an
//!   explicit argument.  The table is therefore a `const fn` match rather than
//!   a `Vec`, which also removes the linear `find` upstream does per pragma.
//! * **Errors** render through `GenericError` carrying the upstream
//!   constructor name, exactly as `monad/builtin.rs` does and for the same
//!   reason (the shared `TypeError` enum has ten variants, and widening it is
//!   not this module's to do).

use crate::monad::base::{RangeId, TCErr, TypeError, TypeErrorData, Tc, TCM};
use crate::monad::builtin::{bind_builtin_name, bind_primitive, get_builtin, PrimFun};
use crate::monad::context::{CheckpointId, ContextId};
use crate::monad::state::{
    Defn, DefnPatch, Definition, IsAbstract, IsOpaque, Language, PrimitiveData,
};
use crate::rules::term;
use crate::syntax_internal::{Abs, Blocker, Dom, NamedNameId, QNameId, SortId, Tier, Type, Univ};
use agda_syntax::abstract_syntax::name::KindOfName;
use agda_syntax::abstract_syntax::{self as a};
use agda_syntax::scope::base::ResolvedName;
use agda_syntax::builtin::{BuiltinId, IsBuiltin, PrimitiveId};
use agda_syntax::common::{self, default_arg_info, Relevance};

/* -------------------------------------------------------------------------- */
/* BuiltinSort                                                                */
/* -------------------------------------------------------------------------- */

/// `BuiltinSort` (upstream `Monad/Base.hs`).
///
/// Upstream's six `pattern` synonyms (`SortProp`, `SortSet`, …) are just the
/// two parameterised constructors at fixed `Univ`s, so they are not repeated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuiltinSort {
    /// `SortUniv u`: `Prop`/`Set`/`SSet`.
    SortUniv(Univ),
    /// `SortOmega u`: `Propω`/`Setω`/`SSetω`.
    SortOmega(Univ),
    /// `SortIntervalUniv`.
    SortIntervalUniv,
    /// `SortLevelUniv`.
    SortLevelUniv,
}

impl BuiltinSort {
    /// The `Sort` the constant denotes:
    ///
    /// ```haskell
    /// SortUniv u       -> Univ u $ ClosedLevel 0
    /// SortOmega u      -> Inf u 0
    /// SortIntervalUniv -> IntervalUniv
    /// SortLevelUniv    -> LevelUniv
    /// ```
    fn sort(self, tc: &mut Tc<'_>, tier: Tier) -> SortId {
        use crate::syntax_internal::NodeTag;
        match self {
            BuiltinSort::SortUniv(u) => {
                let l = tc.st.terms.closed_level(tier, 0);
                tc.st.terms.univ_sort(tier, u, l)
            }
            BuiltinSort::SortOmega(u) => tc.st.terms.inf_sort(tier, u, 0),
            BuiltinSort::SortIntervalUniv => {
                tc.st.terms.nullary_sort(tier, NodeTag::IntervalUniv)
            }
            BuiltinSort::SortLevelUniv => tc.st.terms.nullary_sort(tier, NodeTag::LevelUniv),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* BuiltinDescriptor                                                          */
/* -------------------------------------------------------------------------- */

/// The expected type of a builtin, as a function of the state.  Upstream's
/// `TCM Type` field; see the module's deviation note.
type TypeOf = fn(&mut Tc<'_>) -> TCM<Type>;

/// Upstream's `Term -> TCM ()` verification hook, the second field of
/// `BuiltinPrim`.
type VerifyOf = fn(&mut Tc<'_>, crate::syntax_internal::TermId) -> TCM<()>;

/// `BuiltinDescriptor`, restricted to the arms this port can discharge.
///
/// `BuiltinUnknown` is **not** represented: every one of its upstream entries
/// (`PATH`, `REWRITE`, `EQUALITY`, `QUOTIENTCONSTRUCTOR`, …) carries a
/// verification hook whose absence would turn a check into an accept.
#[derive(Clone)]
pub enum BuiltinDescriptor {
    /// `BuiltinData t cs`.
    Data(TypeOf, &'static [BuiltinId]),
    /// `BuiltinDataCons t`.
    DataCons(TypeOf),
    /// `BuiltinPrim p axioms`.  The third field **is** upstream's `axioms` hook,
    /// and carrying it is not optional: `verifyPlus` and friends are what stop
    /// `{-# BUILTIN NATPLUS f #-}` from being accepted for an `f` that is not
    /// addition, which is a wrong accept of exactly the shape this module
    /// exists to prevent.  An entry whose hook cannot be reproduced does not go
    /// in the table.
    Prim(PrimitiveId, TypeOf, VerifyOf),
    /// `BuiltinSort s`.  Always reached through `BuiltinNoDefPragma`; upstream
    /// `__IMPOSSIBLE__`s on it in `bindBuiltinInfo`.
    Sort(BuiltinSort),
    /// `BuiltinPostulate rel t`.
    Postulate(Relevance, TypeOf),
    /// `BuiltinUnknown (Just t) verify`: "Builtin of any kind", whose type is
    /// *checked* against `t`.
    ///
    /// # Only the `Just`, and only the trivial hook
    ///
    /// Upstream's constructor is `BuiltinUnknown (Maybe (TCM Type)) (Term ->
    /// Type -> TCM ())`.  This variant is deliberately narrower on both fields,
    /// and each narrowing is the same soundness argument the `Prim` variant's
    /// doc makes:
    ///
    /// * `Nothing` means "infer the type", i.e. accept the name at whatever
    ///   type it happens to have.  No entry in this table needs it, and one
    ///   that did would be binding a builtin with *no* constraint on the name
    ///   at all — so it is not representable here rather than representable and
    ///   unused.
    /// * The hook is dropped, so an entry may go in **only if** its upstream
    ///   hook is `const $ const $ return ()`.  Both entries that use this
    ///   variant today (`EQUIV`, `EQUIVFUN`) have exactly that hook; an entry
    ///   whose hook does real verification would be a wrong accept waiting to
    ///   happen and does not go in the table, as the module header requires.
    Unknown(TypeOf),
    /// `BuiltinUnknown (Just t) f` whose hook `f` does real verification.
    /// The hook is carried, so the soundness argument above does not apply:
    /// the entry is as strict as upstream's.  Only `PATH` (`verifyPath`) uses
    /// it.
    UnknownVerified(TypeOf, VerifyTermType),
}

/// Upstream's `Term -> Type -> TCM ()` hook, the second field of
/// `BuiltinUnknown`.
type VerifyTermType = fn(&mut Tc<'_>, crate::syntax_internal::TermId, Type) -> TCM<()>;

/// `findBuiltinInfo`, as a match rather than a `find` over a list.
///
/// **Adding an entry is a soundness-relevant change.**  See the module header
/// for the two conditions an entry has to satisfy.
#[must_use]
pub fn find_builtin_info(b: BuiltinId) -> Option<BuiltinDescriptor> {
    use BuiltinDescriptor as D;
    use BuiltinId as B;
    Some(match b {
        // `(builtinProp |-> BuiltinSort SortProp)` and its five siblings.
        B::BuiltinProp => D::Sort(BuiltinSort::SortUniv(Univ::UProp)),
        B::BuiltinSet => D::Sort(BuiltinSort::SortUniv(Univ::UType)),
        B::BuiltinStrictSet => D::Sort(BuiltinSort::SortUniv(Univ::USSet)),
        B::BuiltinPropOmega => D::Sort(BuiltinSort::SortOmega(Univ::UProp)),
        B::BuiltinSetOmega => D::Sort(BuiltinSort::SortOmega(Univ::UType)),
        B::BuiltinSSetOmega => D::Sort(BuiltinSort::SortOmega(Univ::USSet)),
        // `(builtinLevelUniv |-> BuiltinSort SortLevelUniv)`.
        B::BuiltinLevelUniv => D::Sort(BuiltinSort::SortLevelUniv),
        // `(builtinLevel |-> builtinPostulate tLevelUniv)`.
        //
        // Upstream additionally runs `setConstTranspAxiom` (ported, in
        // `bind_builtin_info`'s `Postulate` arm) and `addHaskellPragma q "=
        // type ()"` (compilation-only).
        B::BuiltinLevel => D::Postulate(common::relevant(), t_level_univ),
        // The size builtins (`Rules/Builtin.hs:306-313`):
        //
        //   (builtinSizeUniv |-> builtinPostulate tsetOmega) -- SizeUniv : Setω
        //   (builtinSize     |-> builtinPostulate tSizeUniv)
        //   (builtinSizeLt   |-> builtinPostulate (tsize ..--> tSizeUniv))
        //   (builtinSizeSuc  |-> builtinPostulate (tsize --> tsize))
        //   (builtinSizeInf  |-> builtinPostulate tsize)
        //   (builtinSizeMax  |-> builtinPostulate (tsize --> tsize --> tsize))
        //
        // `bindBuiltinNoDef` requires `--sized-types` for all six
        // (`requireOptionSizedTypes`, `:946`), runs `builtinSizeHook`, and
        // gives `SIZEUNIV` a clause reducing it to the sort.
        B::BuiltinSizeUniv => D::Postulate(common::relevant(), t_set_omega),
        B::BuiltinSize => D::Postulate(common::relevant(), t_size_univ),
        B::BuiltinSizeLt => D::Postulate(common::relevant(), t_size_lt),
        B::BuiltinSizeSuc => D::Postulate(common::relevant(), t_size_to_size),
        B::BuiltinSizeInf => D::Postulate(common::relevant(), t_size),
        B::BuiltinSizeMax => D::Postulate(common::relevant(), t_size_to_size_to_size),
        // `(builtinLevelZero |-> BuiltinPrim PrimLevelZero (const $ return ()))`
        // and its two siblings.  The types are `Primitive.hs`'s
        // `mkPrimLevelZero`/`Suc`/`Max`, i.e. `primType` at `Lvl`,
        // `Lvl -> Lvl` and `Lvl -> Lvl -> Lvl`.
        B::BuiltinLevelZero => D::Prim(PrimitiveId::PrimLevelZero, t_level, verify_nothing),
        B::BuiltinLevelSuc => D::Prim(PrimitiveId::PrimLevelSuc, t_level_to_level, verify_nothing),
        // `verifyMax maxV = return ()  -- TODO: make max a postulate`.
        B::BuiltinLevelMax => D::Prim(
            PrimitiveId::PrimLevelMax,
            t_level_to_level_to_level,
            verify_nothing,
        ),

        // ---- the seven opaque base types ----------------------------------
        //
        // Every one of these is `builtinPostulate tset` upstream, verbatim,
        // except `IO` which is `builtinPostulate (tset --> tset)`:
        //
        //     (builtinWord64   |-> builtinPostulate tset)
        //     (builtinFloat    |-> builtinPostulate tset)
        //     (builtinChar     |-> builtinPostulate tset)
        //     (builtinString   |-> builtinPostulate tset)
        //     (builtinQName    |-> builtinPostulate tset)
        //     (builtinAgdaMeta |-> builtinPostulate tset)
        //     (builtinIO       |-> builtinPostulate (tset --> tset))
        //
        // There is no verification hook to withhold and no type to get wrong:
        // the whole content of the descriptor is "a postulate of type `Set`",
        // and [`bind_builtin_info`]'s `Postulate` arm already runs upstream's
        // two checks in full — `checkExpr e tset`, then `Axiom{} <- theDef`,
        // else `BuiltinMustBePostulate`.  That is why these seven go in as a
        // block while `SIGMA`, `INTEGER` and the reflection groups do not:
        // those need a type builder or a `bind*` hook that is not here yet.
        //
        // # What upstream does that this does not
        //
        // `bindBuiltinInfo`'s `Postulate` arm runs, for five of these seven:
        //
        // ```haskell
        // when (s == builtinChar)   $ setConstTranspAxiom q >> addHaskellPragma q "= type Char"
        // when (s == builtinString) $ setConstTranspAxiom q >> addHaskellPragma q "= type Data.Text.Text"
        // when (s == builtinFloat)  $ setConstTranspAxiom q >> addHaskellPragma q "= type Double"
        // when (s == builtinWord64) $ setConstTranspAxiom q >> addHaskellPragma q "= type MAlonzo.RTE.Word64"
        // ```
        //
        // `addHaskellPragma` is compilation only.  `setConstTranspAxiom` sets
        // `Axiom{ axiomConstTransp = True }`, which `primTransHComp` reads
        // positionally (`Primitive/Cubical.hs:580`: `Axiom constTransp |
        // constTransp`), so it is ported in `bind_builtin_info`'s `Postulate`
        // arm.  (An earlier version of this note called the field write-only
        // on the strength of a grep for its name; the positional reader is
        // what that grep missed.)
        //
        // `builtinSizeHook` is also skipped for all seven: it is a no-op for
        // every builtin that is not in `sizeBuiltins`, and none of these is.
        B::BuiltinWord64
        | B::BuiltinFloat
        | B::BuiltinChar
        | B::BuiltinString
        | B::BuiltinQName
        | B::BuiltinAgdaMeta => D::Postulate(common::relevant(), t_set),
        B::BuiltinIO => D::Postulate(common::relevant(), t_set_to_set),

        // ---- the four `Agda.Builtin` data types with no verification hook --
        //
        // Each is `BuiltinData` plus its `BuiltinDataCons`, and each has a
        // check that `bind_builtin_info` performs in full: `inductiveCheck`
        // for the arity, `check_expr` against the type for every constructor.
        // What upstream does *beyond* that for these four is
        // `bindAndSetHaskellCode`/`addHaskellPragma`, which is compilation
        // only.
        //
        // `(builtinBool |-> BuiltinData tset [builtinTrue, builtinFalse])`.
        B::BuiltinBool => D::Data(t_set, &[B::BuiltinTrue, B::BuiltinFalse]),
        B::BuiltinTrue | B::BuiltinFalse => D::DataCons(t_bool),
        // `(builtinNat |-> BuiltinData tset [builtinZero, builtinSuc])`.
        B::BuiltinNat => D::Data(t_set, &[B::BuiltinZero, B::BuiltinSuc]),
        B::BuiltinZero => D::DataCons(t_nat),
        B::BuiltinSuc => D::DataCons(t_nat_to_nat),
        // `(builtinUnit |-> BuiltinData tset [builtinUnitUnit])`, with
        // upstream's comment "actually record, but they are treated the same".
        B::BuiltinUnit => D::Data(t_set, &[B::BuiltinUnitUnit]),
        // ---- the seven `Agda.Builtin.Nat` primitives ----------------------
        //
        // Types from `Primitive.hs`'s `primitiveFunctions`; hooks from
        // `Rules/Builtin.hs`'s `verifyPlus`/`verifyMinus`/… transcribed
        // equation for equation.  **The hooks are the point**: without them a
        // `{-# BUILTIN NATPLUS f #-}` would be accepted for any
        // `f : Nat → Nat → Nat`.
        B::BuiltinNatPlus => D::Prim(PrimitiveId::PrimNatPlus, t_nat2, verify_plus),
        B::BuiltinNatMinus => D::Prim(PrimitiveId::PrimNatMinus, t_nat2, verify_minus),
        B::BuiltinNatTimes => D::Prim(PrimitiveId::PrimNatTimes, t_nat2, verify_times),
        B::BuiltinNatDivSucAux => {
            D::Prim(PrimitiveId::PrimNatDivSucAux, t_nat4, verify_div_suc_aux)
        }
        B::BuiltinNatModSucAux => {
            D::Prim(PrimitiveId::PrimNatModSucAux, t_nat4, verify_mod_suc_aux)
        }
        B::BuiltinNatEquals => D::Prim(PrimitiveId::PrimNatEquality, t_nat_rel, verify_equals),
        B::BuiltinNatLess => D::Prim(PrimitiveId::PrimNatLess, t_nat_rel, verify_less),

        // ---- `Agda.Builtin.List` -------------------------------------------
        //
        // `(builtinList |-> BuiltinData (tset --> tset) [builtinNil, builtinCons])`
        // and its two `BuiltinDataCons` rows, verbatim.
        //
        // These three were written, measured and **withheld** (see this
        // module's header as it stood before this commit): `bindBuiltinData`
        // checks `_∷_` against `hPi "A" tset (tv0 --> el (list v0) --> el
        // (list v0))`, an *eta-contracted* constructor checked against a
        // function type, and this build could not do that — so enabling them
        // would have turned a conversion gap into a wrong rejection of a
        // correct `{-# BUILTIN LIST #-}` pragma.
        //
        // That gap is closed.  It was `absBody`: `conversion`'s `equalFun`
        // read a `NoAbs` codomain without raising it, so `(x : A) (xs : L A) →
        // L A` (an `A.Pi`, hence `Abs`) and the ascribed `A → L A → L A` (an
        // `A.Fun`, hence `NoAbs`) compared `@0` against `@1`.  See
        // [`crate::conversion::open_abs_type`].
        B::BuiltinList => D::Data(t_set_to_set, &[B::BuiltinNil, B::BuiltinCons]),
        B::BuiltinNil => D::DataCons(t_nil),
        B::BuiltinCons => D::DataCons(t_cons),

        // ---- `Agda.Builtin.Maybe` ------------------------------------------
        //
        // ```haskell
        // (builtinMaybe   |-> BuiltinData (tset --> tset) [builtinNothing, builtinJust])
        // (builtinNothing |-> BuiltinDataCons (hPi "A" tset (el (tMaybe v0))))
        // (builtinJust    |-> BuiltinDataCons (hPi "A" tset (tv0 --> el (tMaybe v0))))
        // ```
        //
        // Structurally `LIST` with one constructor's argument dropped, and it
        // goes in for the same reason that block did: `bindBuiltinData` checks
        // the source `just : {a} {A : Set a} → A → Maybe A` against the
        // monomorphic `{A : Set} → A → Maybe A`, which needs the implicit
        // insertion and the `absBody` fix that `LIST` already proved out —
        // `Agda/Builtin/List.agda` is the same `{a} (A : Set a)` shape and
        // checks to exit 0 on this build.
        B::BuiltinMaybe => D::Data(t_set_to_set, &[B::BuiltinNothing, B::BuiltinJust]),
        B::BuiltinNothing => D::DataCons(t_nothing),
        B::BuiltinJust => D::DataCons(t_just),

        // ---- `Agda.Builtin.Sigma` ------------------------------------------
        //
        // ```haskell
        // (builtinSigma |-> BuiltinData (runNamesT [] $
        //                     hPi' "la" (el $ cl primLevel) $ \ a ->
        //                     hPi' "lb" (el $ cl primLevel) $ \ b ->
        //                     nPi' "A" (sort . tmSort <$> a) $ \ bA ->
        //                     nPi' "B" (el' a bA --> (sort . tmSort <$> b)) $ \ bB ->
        //                     ((sort . tmSort) <$> (cl primLevelMax <@> a <@> b)))
        //                    [BuiltinSigmaCon])
        // ```
        //
        // The constructor list is `[BuiltinSigmaCon]` and that is *all* it is
        // used for: `bindBuiltinInfo`'s `BuiltinData` arm passes its length to
        // `inductiveCheck`.  `SIGMACON` has **no row of its own** in
        // `coreBuiltins` — nothing binds it, upstream included — so
        // [`find_builtin_info`] goes on answering `None` for it and
        // `the_withheld_rows_are_still_withheld` keeps that checked.
        //
        // # Why this row needs `bindBuiltinSigma` and not just a type
        //
        // The type above pins the *parameters* (`{la lb} (A : Set la) (B : A →
        // Set lb) → Set (la ⊔ lb)`) and `inductiveCheck` pins "record, one
        // constructor, not coinductive".  Neither says anything about the two
        // **fields**, and `getSigmaKit` — what every consumer actually uses —
        // reads `recFields = [fst, snd]` and hands out projections on the
        // strength of that ordering.  A record with the fields the other way
        // round has exactly the type above, so without
        // [`bind_builtin_sigma`]'s telescope check a swapped `Σ` would be
        // accepted and `fst` would then project the second component, with no
        // error anywhere.  The check is transcribed pattern for pattern.
        B::BuiltinSigma => D::Data(t_sigma, &[B::BuiltinSigmaCon]),

        // ---- `Agda.Builtin.Int` --------------------------------------------
        //
        // ```haskell
        // (builtinInteger       |-> BuiltinData tset [builtinIntegerPos, builtinIntegerNegSuc])
        // (builtinIntegerPos    |-> BuiltinDataCons (tnat --> tinteger))
        // (builtinIntegerNegSuc |-> BuiltinDataCons (tnat --> tinteger))
        // ```
        //
        // `bindBuiltinInt = bindAndSetHaskellCode builtinInteger "= type
        // Integer"`, whose whole non-compilation content is `bindBuiltinName`,
        // so [`bind_builtin_info`]'s `_ =>` arm is that hook in full.
        //
        // **`bindBuiltinData` is deliberately not used here**, and could not
        // be: its doc says "only for datatypes with distinct arities of
        // constructors", and `pos` and `negsuc` both have arity 1, so the sort
        // that pairs `zero` with `ZERO` would have nothing to go on.  Upstream
        // binds them the other way — three separate pragmas, one per name,
        // which is exactly what `Agda/Builtin/Int.agda` writes — and each is
        // checked against `Nat → Int`.
        //
        // That check does *not* tell `pos` from `negsuc`: they have the same
        // type, so `{-# BUILTIN INTEGERPOS negsuc #-}` typechecks.  **It
        // typechecks upstream too** — `coreBuiltins` has these two rows and no
        // hook, and `agda` 2.9.0 accepts the swap (measured, not assumed; see
        // `scripts/sigma-builtin-oracle.sh`'s `AccIntSwapped`) — so this is
        // parity rather than a gap introduced here.  What the two constructors
        // *mean* is fixed by `Primitive.hs`'s `ToTerm`/`FromTerm Integer`
        // round-trip through `LitNat`, and neither of those is ported, so
        // nothing in this build reads the pair at all yet.
        B::BuiltinInteger => D::Data(t_set, &[B::BuiltinIntegerPos, B::BuiltinIntegerNegSuc]),
        B::BuiltinIntegerPos | B::BuiltinIntegerNegSuc => D::DataCons(t_nat_to_integer),

        // ---- Agda.Primitive.Cubical ---------------------------------------
        //
        // Every one of these gates on `requireCubical CWithoutGlue`, which is
        // now [`crate::primitive::cubical::base::require_cubical`] and reads
        // `PragmaOptions::cubical`.  Before it existed the whole block was
        // withheld — see the module header's `requireCubical` bullet, which
        // this commit discharges.
        //
        // `(builtinIntervalUniv |-> BuiltinSort SortIntervalUniv)`.
        B::BuiltinIntervalUniv => D::Sort(BuiltinSort::SortIntervalUniv),
        // `(builtinInterval |-> BuiltinData (requireCubical CWithoutGlue >>
        //                        return (sort IntervalUniv)) [builtinIZero, builtinIOne])`.
        B::BuiltinInterval => D::Data(t_interval_univ, &[B::BuiltinIZero, B::BuiltinIOne]),
        // `(builtinIZero |-> BuiltinDataCons tinterval)` and its sibling.
        B::BuiltinIZero | B::BuiltinIOne => D::DataCons(t_interval),
        // `(builtinPartial  |-> BuiltinPrim PrimPartial  (const $ return ()))`
        // `(builtinPartialP |-> BuiltinPrim PrimPartialP (const $ return ()))`
        //
        // The hook is genuinely `const $ return ()` upstream: the *type* is
        // what constrains the name, and it comes from `primitiveFunctions`.
        B::BuiltinPartial => D::Prim(PrimitiveId::PrimPartial, t_partial, verify_nothing),
        B::BuiltinPartialP => D::Prim(PrimitiveId::PrimPartialP, t_partial_p, verify_nothing),
        // `(builtinIsOne |-> builtinPostulateC CWithoutGlue (tinterval --> return (ssort $ ClosedLevel 0)))`.
        B::BuiltinIsOne => D::Postulate(common::relevant(), t_is_one),
        // `(builtinItIsOne |-> builtinPostulateC CWithoutGlue (elSSet $ primIsOne <@> primIOne))`.
        B::BuiltinItIsOne => D::Postulate(common::relevant(), t_it_is_one),
        B::BuiltinIsOne1 => D::Postulate(common::relevant(), t_is_one1),
        B::BuiltinIsOne2 => D::Postulate(common::relevant(), t_is_one2),
        B::BuiltinIsOneEmpty => D::Postulate(common::relevant(), t_is_one_empty),
        // `(builtinPathP |-> builtinPostulateC CWithoutGlue …)`, plus
        // `builtinPathPHook`, which `bind_builtin_info` runs; see
        // [`path_p_hook`].
        B::BuiltinPathP => D::Postulate(common::relevant(), t_path_p),
        // `(builtinPath |-> BuiltinUnknown (Just …) verifyPath)`.
        B::BuiltinPath => D::UnknownVerified(t_path, verify_path),
        // `(builtinSub   |-> builtinPostulateC CWithoutGlue …)`
        // `(builtinSubIn |-> builtinPostulateC CWithoutGlue …)`
        B::BuiltinSub => D::Postulate(common::relevant(), t_sub),
        B::BuiltinSubIn => D::Postulate(common::relevant(), t_sub_in),

        // ---- Agda.Builtin.Cubical.Equiv ------------------------------------
        //
        // `(builtinEquiv    |-> BuiltinUnknown (Just …) (const $ const $ return ()))`
        // `(builtinEquivFun |-> BuiltinUnknown (Just …) (const $ const $ return ()))`
        //
        // The hook really is trivial for both: the *type* is the whole of the
        // constraint, which is why these two may use `D::Unknown` at all (see
        // its doc).
        //
        // # Why `EQUIVPROOF` and `TRANSPPROOF` are **not** here
        //
        // Their upstream hooks are equally trivial, so the variant is not what
        // stops them.  What stops them is that nothing in this port can *read*
        // either one: `builtinEquivProof` is used only by
        // `Primitive/Cubical/Glue.hs`'s `doGlueKanOp` and `builtinTranspProof`
        // only by `HCompU.hs`'s `doHCompUKanOp`, and neither is ported.  An
        // entry would be a producer with no consumer, and a soundness-relevant
        // one: their types are the longest in the table (`EQUIVPROOF`'s alone
        // spans `primSigma`, `primPath` and `primSub`), so a transcription
        // slip would silently admit a *wrong* `equivProof` and there is no test
        // in this port that could see it, because the only module that binds
        // either — `Agda/Builtin/Cubical/Equiv.agda` and `HCompU.agda` — stops
        // earlier on an unported extended lambda.  They go in when
        // `doGlueKanOp` does, and are verifiable the same day.
        B::BuiltinEquiv => D::Unknown(t_equiv),
        B::BuiltinEquivFun => D::Unknown(t_equiv_fun),
        // Added with `doGlueKanOp`/`doHCompUKanOp`, their readers, per the
        // note above; the binding in `Agda/Builtin/Cubical/Equiv.agda` and
        // `HCompU.agda` checks the library's definitions against these types.
        B::BuiltinEquivProof => D::Unknown(t_equiv_proof),
        B::BuiltinTranspProof => D::Unknown(t_transp_proof),

        // ---- `Agda.Builtin.Reflection` ------------------------------------
        //
        // A hundred one-line rows with no verification hook; see
        // [`crate::rules::builtin_reflection`]'s header.
        _ => return crate::rules::builtin_reflection::find(b),
    })
}

/// `builtinKindOfName`.
#[must_use]
pub fn builtin_kind_of_name(b: BuiltinId) -> Option<KindOfName> {
    Some(match find_builtin_info(b)? {
        BuiltinDescriptor::DataCons(_) => KindOfName::ConName,
        // Upstream's comment: "Andreas, 2020-04-13: Crude.  Could be @RecName@."
        BuiltinDescriptor::Data(..) => KindOfName::DataName,
        BuiltinDescriptor::Prim(..) | BuiltinDescriptor::Sort(_) => KindOfName::PrimName,
        BuiltinDescriptor::Postulate(..) => KindOfName::AxiomName,
        // `BuiltinUnknown{} -> OtherDefName`.
        BuiltinDescriptor::Unknown(_) | BuiltinDescriptor::UnknownVerified(..) => {
            KindOfName::OtherDefName
        }
    })
}

/* -------------------------------------------------------------------------- */
/* The type builders                                                          */
/* -------------------------------------------------------------------------- */

/// `sort s`: `El (univSort s) (Sort s)`.
fn sort_as_type(tc: &mut Tc<'_>, s: SortId) -> Type {
    let us = crate::conversion::sorts::univ_sort_of(tc, Tier::Scratch, s)
        .unwrap_or_else(|_| tc.st.terms.univ_sort_of(Tier::Scratch, s));
    let term = tc.st.terms.sort_term(Tier::Scratch, s);
    Type { sort: us, term }
}

/// `tsetOmega = pure $ sort $ Inf UType 0` (`Primitive/Base.hs`).
fn t_set_omega(tc: &mut Tc<'_>) -> TCM<Type> {
    let s = tc.st.terms.inf_sort(Tier::Scratch, Univ::UType, 0);
    Ok(sort_as_type(tc, s))
}

/// `tSizeUniv = pure $ sort SizeUniv`.
fn t_size_univ(tc: &mut Tc<'_>) -> TCM<Type> {
    let s = tc
        .st
        .terms
        .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::SizeUniv);
    Ok(sort_as_type(tc, s))
}

/// `tsize = El sSizeUniv <$> primSize` (`Rules/Builtin.hs:453`).
fn t_size(tc: &mut Tc<'_>) -> TCM<Type> {
    let term = get_builtin(tc, BuiltinId::BuiltinSize).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(BuiltinId::BuiltinSize))
    })?;
    let sort = tc
        .st
        .terms
        .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::SizeUniv);
    Ok(Type { sort, term })
}

/// `tsize ..--> tSizeUniv`: a shape-irrelevant domain (`Primitive/Base.hs:38`).
fn t_size_lt(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_size(tc)?;
    let b = t_size_univ(tc)?;
    let mut ai = default_arg_info();
    ai.modality.relevance = agda_syntax::common::shape_irrelevant();
    Ok(arrow_with(tc, ai, a, b))
}

/// `tsize --> tsize`.
fn t_size_to_size(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_size(tc)?;
    let b = t_size(tc)?;
    Ok(arrow(tc, a, b))
}

/// `tsize --> tsize --> tsize`.
fn t_size_to_size_to_size(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_size(tc)?;
    let bc = t_size_to_size(tc)?;
    Ok(arrow(tc, a, bc))
}

/// `tLevelUniv = pure $ sort LevelUniv`.
fn t_level_univ(tc: &mut Tc<'_>) -> TCM<Type> {
    let s = BuiltinSort::SortLevelUniv.sort(tc, Tier::Scratch);
    Ok(sort_as_type(tc, s))
}

/// `el primLevel`, i.e. `primType (undefined :: Lvl)`: `El (mkType 0) Level`.
///
/// Needs `BUILTIN LEVEL` to be bound already, which it is: `Agda.Primitive`
/// binds it three declarations before `LEVELZERO`, and upstream has the same
/// ordering requirement (`primLevel` is `getBuiltin builtinLevel`).
pub(crate) fn t_level(tc: &mut Tc<'_>) -> TCM<Type> {
    let term = get_builtin(tc, BuiltinId::BuiltinLevel).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(
            BuiltinId::BuiltinLevel,
        ))
    })?;
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    Ok(Type { sort: s, term })
}

/// `a --> b`: `El (funSort (getSort a) (getSort b)) (Pi (defaultDom a) (NoAbs "_" b))`.
fn arrow(tc: &mut Tc<'_>, a: Type, b: Type) -> Type {
    arrow_with(tc, default_arg_info(), a, b)
}

/// `garr f a b` with the domain's `ArgInfo` given.
fn arrow_with(tc: &mut Tc<'_>, ai: agda_syntax::common::ArgInfo, a: Type, b: Type) -> Type {
    let info = tc.st.terms.intern_arg_info(ai);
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

/// `primType (undefined :: Lvl -> Lvl)`.
fn t_level_to_level(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_level(tc)?;
    let b = t_level(tc)?;
    Ok(arrow(tc, a, b))
}

/// `primType (undefined :: Op Lvl)`.
fn t_level_to_level_to_level(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_level(tc)?;
    let bc = t_level_to_level(tc)?;
    Ok(arrow(tc, a, bc))
}

/// `tset = pure $ sort (mkType 0)`, i.e. `Set₀` as a type.
fn t_set(tc: &mut Tc<'_>) -> TCM<Type> {
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    Ok(sort_as_type(tc, s))
}

/// `tset --> tset`.
fn t_set_to_set(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_set(tc)?;
    let b = t_set(tc)?;
    Ok(arrow(tc, a, b))
}

/// `el <builtin>`: `El (mkType 0) (Def q [])`, the shape every `primNat`,
/// `primBool`, … has.
fn t_el_builtin(tc: &mut Tc<'_>, b: BuiltinId) -> TCM<Type> {
    let term = get_builtin(tc, b).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(b))
    })?;
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    Ok(Type { sort: s, term })
}

/// `tnat = el primNat`.
fn t_nat(tc: &mut Tc<'_>) -> TCM<Type> {
    t_el_builtin(tc, BuiltinId::BuiltinNat)
}

/// `tnat --> tnat`.
fn t_nat_to_nat(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_nat(tc)?;
    let b = t_nat(tc)?;
    Ok(arrow(tc, a, b))
}

/// `tbool = el primBool`.
fn t_bool(tc: &mut Tc<'_>) -> TCM<Type> {
    t_el_builtin(tc, BuiltinId::BuiltinBool)
}

/// `hPi "A" tset body`: a hidden dependent function over `Set₀`.
fn h_pi_set(tc: &mut Tc<'_>, name: &str, body: Type) -> TCM<Type> {
    let a = t_set(tc)?;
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
    let cod = Abs::abs(agda_utils::intern(name), body.sort);
    let s = crate::conversion::sorts::pi_sort_of(tc, Tier::Scratch, a.sort, cod)
        .unwrap_or_else(|_| tc.st.terms.pi_sort(Tier::Scratch, dom, a.sort, cod));
    let term = tc
        .st
        .terms
        .pi(Tier::Scratch, dom, Abs::abs(agda_utils::intern(name), body));
    Ok(Type { sort: s, term })
}

/// `el (list v0)`: `El (mkType 0) (list (Var 0))`, valid under one binder,
/// where `list t = primList <@> t` (`Primitive/Base.hs:130`).
///
/// # Why the *term* is applied, not the name
///
/// `primList` is the term the `BUILTIN LIST` pragma stored, and
/// `bindBuiltinData` stored whatever `checkExpr e =<< (tset --> tset)`
/// elaborated.  For `Agda.Builtin.List`'s
///
/// ```agda
/// data List {a} (A : Set a) : Set a
/// ```
///
/// that is `List {lzero}` — the hidden level argument has already been solved
/// against `tset`.  Rebuilding `Def List [v0]` from the `QName` instead drops
/// it, and `v0 : Set` then lands in the *level* slot: `NIL` and `CONS` were
/// checked against a type that does not typecheck, and `{-# BUILTIN LIST #-}`
/// on the real `Agda.Builtin.List` was rejected with `[UnequalTerms]`.
/// Applying the stored term carries the solved parameters with it, whatever
/// they are, which is what `<@>` does.
fn t_list_v0(tc: &mut Tc<'_>) -> TCM<Type> {
    t_builtin_at_v0(tc, BuiltinId::BuiltinList)
}

/// `el (tMaybe v0)`: the `MAYBE` counterpart of [`t_list_v0`], and every word
/// of that function's note applies here for the same reason —
/// `Agda/Builtin/Maybe.agda` is `data Maybe {a} (A : Set a)`, so the stored
/// term already carries the solved `{lzero}`.
fn t_maybe_v0(tc: &mut Tc<'_>) -> TCM<Type> {
    t_builtin_at_v0(tc, BuiltinId::BuiltinMaybe)
}

/// The shared body of [`t_list_v0`] and [`t_maybe_v0`]: `el (b <@> v0)`.
fn t_builtin_at_v0(tc: &mut Tc<'_>, b: BuiltinId) -> TCM<Type> {
    let f = get_builtin(tc, b).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(b))
    })?;
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let info = tc.st.terms.intern_arg_info(default_arg_info());
    let term = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        f,
        &[crate::syntax_internal::Elim::Apply(info, v0)],
    );
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    Ok(Type { sort: s, term })
}

/* -------------------------------------------------------------------------- */
/* The cubical type builders                                                  */
/* -------------------------------------------------------------------------- */
//
// These use `crate::primitive::build::Build` rather than the hand-rolled
// de Bruijn arithmetic above, because a `pPi'` nest four binders deep is
// exactly where counting indices by hand stops being reviewable.  `Build`
// identifies a variable by its *level*, so a body closure names the binder it
// means and cannot silently mean a different one at a different depth.

use crate::primitive::build::Build;
use crate::primitive::cubical::base::{prim_interval_type, require_cubical};
use crate::syntax_internal::TermId;

/// `requireCubical CWithoutGlue >> return (sort IntervalUniv)`: the type of
/// `I` itself.
fn t_interval_univ(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let s = BuiltinSort::SortIntervalUniv.sort(tc, Tier::Scratch);
    Ok(sort_as_type(tc, s))
}

/// `tinterval`: `El IntervalUniv I`, the type `i0` and `i1` inhabit.
fn t_interval(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    prim_interval_type(tc)
}

/// `primPartial`'s type, from `primitiveFunctions`.
fn t_partial(tc: &mut Tc<'_>) -> TCM<Type> {
    prim_type_of(tc, PrimitiveId::PrimPartial)
}

/// `primPartialP`'s type, from `primitiveFunctions`.
fn t_partial_p(tc: &mut Tc<'_>) -> TCM<Type> {
    prim_type_of(tc, PrimitiveId::PrimPartialP)
}

/// `PrimImpl t _ <- lookupPrimitiveFunction p; return t`.
fn prim_type_of(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<Type> {
    let i = crate::primitive::lookup_possibly_trusted_primitive_function(tc, p)?;
    // `lookupPrimitiveFunction`'s `Nothing -> __IMPOSSIBLE__`: a trusted
    // primitive has no Haskell-side type to check a BUILTIN pragma against.
    i.ty.ok_or(TCErr::NotImplemented(
        "a BUILTIN pragma for a trusted primitive (Rules/Builtin.hs \
         lookupPrimitiveFunction's __IMPOSSIBLE__ arm)",
    ))
}

/// `tinterval --> return (ssort $ ClosedLevel 0)`: `I → SSet₀`.
fn t_is_one(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let i = prim_interval_type(b.tc)?;
    let s = b.sset_at(0);
    let cod = b.sort_as_type(s);
    Ok(b.arrow(i, cod))
}

/// `elSSet $ primIsOne <@> primIOne`: `IsOne i1`.
fn t_it_is_one(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let is_one = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIsOne)?;
    let ione = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let mut b = Build::new(tc);
    let t = b.app(is_one, ione);
    Ok(b.el_sset0(t))
}

/// ```haskell
/// nPi' "i" tinterval $ \ i -> nPi' "j" tinterval $ \ j ->
/// nPi' "i1" (elSSet $ primIsOne <@> i) $ \ _ ->
/// elSSet $ primIsOne <@> (primIMax <@> i <@> j)
/// ```
///
/// `IsOne2` is the same with `j` in the third binder, which is the whole
/// difference between the two and the reason they share a builder.
fn t_is_one_k(tc: &mut Tc<'_>, second: bool) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let is_one = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIsOne)?;
    let mut b = Build::new(tc);
    let ti = prim_interval_type(b.tc)?;
    b.npi("i", ti, |b, i| {
        let tj = prim_interval_type(b.tc)?;
        b.npi("j", tj, |b, j| {
            let which = b.var(if second { j } else { i });
            let hyp_t = b.app(is_one, which);
            let hyp = b.el_sset0(hyp_t);
            b.npi("i1", hyp, |b, _| {
                let (iv, jv) = (b.var(i), b.var(j));
                let ij = crate::primitive::cubical::base::imax(b.tc, iv, jv)?;
                let t = b.app(is_one, ij);
                Ok(b.el_sset0(t))
            })
        })
    })
}

fn t_is_one1(tc: &mut Tc<'_>) -> TCM<Type> {
    t_is_one_k(tc, false)
}

fn t_is_one2(tc: &mut Tc<'_>) -> TCM<Type> {
    t_is_one_k(tc, true)
}

/// ```haskell
/// hPi' "l" (el $ cl primLevel) $ \ l ->
/// hPi' "A" (pPi' "o" (cl primIZero) $ \ _ ->
///             el' (cl primLevelSuc <@> l) (Sort . tmSort <$> l)) $ \ bA ->
/// pPi' "o" (cl primIZero) (\ o -> el' l $ gApply' defaultIrrelevantArgInfo bA o)
/// ```
fn t_is_one_empty(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("l", lvl, |b, l| {
        let iz = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
        let dom = cubical_ppi(b, "o", iz, |b, _| {
            let lv = b.var(l);
            let ls = level_suc(b, lv)?;
            let s = b.tm_sort(lv);
            let set_l = b.tc.st.terms.sort_term(Tier::Scratch, s);
            Ok(b.el_at(ls, set_l))
        })?;
        b.hpi("A", dom, |b, ba| {
            let iz = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
            cubical_ppi(b, "o", iz, |b, o| {
                let (bav, ov) = (b.var(ba), b.var(o));
                let applied = b.iapp(bav, ov);
                let lv = b.var(l);
                Ok(b.el_at(lv, applied))
            })
        })
    })
}

/// ```haskell
/// hPi "a" (el primLevel) $
/// nPi "A" (tinterval --> return (sort $ varSort 0)) $
/// (El (varSort 1) <$> varM 0 <@> primIZero) -->
/// (El (varSort 1) <$> varM 0 <@> primIOne) -->
/// return (sort $ varSort 1)
/// ```
///
/// i.e. `{a : Level} (A : I → Set a) → A i0 → A i1 → Set a`.
fn t_path_p(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("a", lvl, |b, a| {
        let ti = prim_interval_type(b.tc)?;
        let av = b.var(a);
        let s = b.tm_sort(av);
        let set_a = b.sort_as_type(s);
        let fam = b.arrow(ti, set_a);
        b.npi("A", fam, |b, ba| {
            let dom = path_endpoint(b, a, ba, BuiltinId::BuiltinIZero)?;
            let dom2 = path_endpoint(b, a, ba, BuiltinId::BuiltinIOne)?;
            let av = b.var(a);
            let s = b.tm_sort(av);
            let res = b.sort_as_type(s);
            let inner = b.arrow(dom2, res);
            Ok(b.arrow(dom, inner))
        })
    })
}

/// `builtinPath`'s type (`Rules/Builtin.hs:114`):
///
/// ```haskell
/// requireCubical CWithoutGlue >>
/// hPi "a" (el primLevel) (
///  hPi "A" (return $ sort $ varSort 0) $
///  (El (varSort 1) <$> varM 0) -->
///  (El (varSort 1) <$> varM 0) -->
///  return (sort $ varSort 1))
/// ```
fn t_path(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let s = b.tm_sort(av);
        let set_a = b.sort_as_type(s);
        b.hpi("A", set_a, |b, ba| {
            let av = b.var(a);
            let bav = b.var(ba);
            let x = b.el_at(av, bav);
            let av = b.var(a);
            let bav = b.var(ba);
            let y = b.el_at(av, bav);
            let av = b.var(a);
            let s = b.tm_sort(av);
            let res = b.sort_as_type(s);
            let inner = b.arrow(y, res);
            Ok(b.arrow(x, inner))
        })
    })
}

/// `verifyPath` (`Rules/Builtin.hs:590`):
///
/// ```haskell
/// verifyPath path t = do
///   let hlam n t = glam (setHiding Hidden defaultArgInfo) n t
///   noConstraints $ equalTerm t path =<< runNamesT [] (
///     hlam "l" $ \ l -> hlam "A" $ \ bA -> cl primPathP <#> l <@> lam "i" (\ _ -> bA))
/// ```
///
/// The bound name must *be* the non-dependent path, `λ {l} {A} → PathP {l}
/// (λ _ → A)`, up to conversion.  Without this hook any `A → A → Set` would be
/// accepted as `PATH`, and `pathView` would then read its arguments as a
/// path's.
fn verify_path(tc: &mut Tc<'_>, path: crate::syntax_internal::TermId, t: Type) -> TCM<()> {
    let pathp = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinPathP)?;
    let mut b = Build::new(tc);
    let rhs = b.hlam("l", |b, l| {
        b.hlam("A", |b, ba| {
            let lv = b.var(l);
            let f = b.happ(pathp, lv);
            let line = b.lam("i", |b, _| Ok(b.var(ba)))?;
            Ok(b.app(f, line))
        })
    })?;
    crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_term(tc, t, path, rhs))
}

/// `El (Set a) (A e)` for an endpoint builtin `e`.
fn path_endpoint(b: &mut Build<'_, '_>, a: u32, ba: u32, e: BuiltinId) -> TCM<Type> {
    let ep = crate::monad::builtin::get_builtin_(b.tc.st, e)?;
    let bav = b.var(ba);
    let applied = b.app(bav, ep);
    let av = b.var(a);
    Ok(b.el_at(av, applied))
}

/// ```haskell
/// hPi' "a" (el $ cl primLevel) $ \ a ->
/// nPi' "A" (el' (cl primLevelSuc <@> a) (Sort . tmSort <$> a)) $ \ bA ->
/// nPi' "φ" (cl tinterval) $ \ phi ->
/// el's a (cl primPartial <#> a <@> phi <@> bA) --> (ssort . atomicLevel <$> a)
/// ```
fn t_sub(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let ls = level_suc(b, av)?;
        let s = b.tm_sort(av);
        let set_a = b.tc.st.terms.sort_term(Tier::Scratch, s);
        let dom = b.el_at(ls, set_a);
        b.npi("A", dom, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.npi("φ", ti, |b, phi| {
                let (av, phiv, bav) = (b.var(a), b.var(phi), b.var(ba));
                let p = partial_app(b, av, phiv, bav)?;
                let av = b.var(a);
                let dom = b.els_at(av, p);
                let av = b.var(a);
                let ss = b.tm_ssort(av);
                let cod = b.sort_as_type(ss);
                Ok(b.arrow(dom, cod))
            })
        })
    })
}

/// ```haskell
/// hPi' "a" (el $ cl primLevel) $ \ a ->
/// hPi' "A" (el' (cl primLevelSuc <@> a) (Sort . tmSort <$> a)) $ \ bA ->
/// hPi' "φ" (cl tinterval) $ \ phi ->
/// nPi' "x" (el' a bA) $ \ x ->
/// el's a $ cl primSub <#> a <@> bA <@> phi <@> lam "o" (\ _ -> x)
/// ```
fn t_sub_in(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let sub = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinSub)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let ls = level_suc(b, av)?;
        let s = b.tm_sort(av);
        let set_a = b.tc.st.terms.sort_term(Tier::Scratch, s);
        let dom = b.el_at(ls, set_a);
        b.hpi("A", dom, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.hpi("φ", ti, |b, phi| {
                let (av, bav) = (b.var(a), b.var(ba));
                let xt = b.el_at(av, bav);
                b.npi("x", xt, |b, x| {
                    // `lam "o" (\ _ -> x)`: the constant partial element.
                    let konst = b.lam("o", |b, _| Ok(b.var(x)))?;
                    let av = b.var(a);
                    let t = b.happ(sub, av);
                    let bav = b.var(ba);
                    let t = b.app(t, bav);
                    let phiv = b.var(phi);
                    let t = b.app(t, phiv);
                    let t = b.app(t, konst);
                    let av = b.var(a);
                    Ok(b.els_at(av, t))
                })
            })
        })
    })
}

/// `cl primPartial <#> a <@> phi <@> bA`.
fn partial_app(b: &mut Build<'_, '_>, a: TermId, phi: TermId, ba: TermId) -> TCM<TermId> {
    let p = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinPartial)?;
    let t = b.happ(p, a);
    let t = b.app(t, phi);
    Ok(b.app(t, ba))
}

/// `cl primLevelSuc <@> l`.
fn level_suc(b: &mut Build<'_, '_>, l: TermId) -> TCM<TermId> {
    let f = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinLevelSuc)?;
    Ok(b.app(f, l))
}

/// `pPi' n φ body`: the domain is `IsOne φ`, **irrelevant** and **finite**.
/// See `crate::primitive::cubical`'s `ppi` on why both flags are load-bearing.
fn cubical_ppi<F>(b: &mut Build<'_, '_>, name: &str, phi: TermId, body: F) -> TCM<Type>
where
    F: FnOnce(&mut Build<'_, '_>, u32) -> TCM<Type>,
{
    let is_one = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinIsOne)?;
    let applied = b.app(is_one, phi);
    let dom = b.el_sset0(applied);
    b.pi_general(common::Hiding::NotHidden, true, true, name, dom, body)
}

/// `builtinPathPHook q`:
///
/// ```haskell
/// modifySignature $ updateDefinition q
///   $ updateDefPolarity id
///   . updateDefArgOccurrences (const [Unused, StrictPos, Mixed, Mixed])
/// ```
///
/// Without this, `PathP`'s four arguments default to whatever the positivity
/// checker infers for an axiom, and `data D : Set where p : PathP … D …` would
/// be judged on the wrong occurrences.
fn path_p_hook(tc: &mut Tc<'_>, q: QNameId) -> TCM<()> {
    use crate::positivity::occurrence::Occurrence as O;
    let Some(d) = tc.st.def_id(q) else {
        return crate::monad::base::impossible();
    };
    tc.st.patch_defn(
        d,
        DefnPatch::DefArgOccurrences(vec![O::Unused, O::StrictPos, O::Mixed, O::Mixed]),
    );
    Ok(())
}

/// `tv0 = el v0`: `El (mkType 0) (Var 0 [])`, valid under one binder.
fn t_v0(tc: &mut Tc<'_>) -> TCM<Type> {
    let term = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let l0 = tc.st.terms.closed_level(Tier::Scratch, 0);
    let s = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l0);
    Ok(Type { sort: s, term })
}

/// `primType (undefined :: Op Nat)`: `Nat → Nat → Nat`.
fn t_nat2(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_nat(tc)?;
    let bc = t_nat_to_nat(tc)?;
    Ok(arrow(tc, a, bc))
}

/// `primType (undefined :: Nat -> Nat -> Op Nat)`: `Nat → Nat → Nat → Nat → Nat`.
fn t_nat4(tc: &mut Tc<'_>) -> TCM<Type> {
    let mut t = t_nat(tc)?;
    for _ in 0..4 {
        let a = t_nat(tc)?;
        t = arrow(tc, a, t);
    }
    Ok(t)
}

/// `primType (undefined :: Rel Nat)`: `Nat → Nat → Bool`.
fn t_nat_rel(tc: &mut Tc<'_>) -> TCM<Type> {
    let b = t_bool(tc)?;
    let n2 = t_nat(tc)?;
    let inner = arrow(tc, n2, b);
    let n1 = t_nat(tc)?;
    Ok(arrow(tc, n1, inner))
}

/// `(builtinNil |-> BuiltinDataCons (hPi "A" tset (el (list v0))))`.
fn t_nil(tc: &mut Tc<'_>) -> TCM<Type> {
    let body = t_list_v0(tc)?;
    h_pi_set(tc, "A", body)
}

/// `(builtinCons |-> BuiltinDataCons (hPi "A" tset (tv0 --> el (list v0) --> el (list v0))))`.
fn t_cons(tc: &mut Tc<'_>) -> TCM<Type> {
    let head = t_v0(tc)?;
    let tail = t_list_v0(tc)?;
    let out = t_list_v0(tc)?;
    let inner = arrow(tc, tail, out);
    let body = arrow(tc, head, inner);
    h_pi_set(tc, "A", body)
}

/// `(builtinNothing |-> BuiltinDataCons (hPi "A" tset (el (tMaybe v0))))`.
fn t_nothing(tc: &mut Tc<'_>) -> TCM<Type> {
    let body = t_maybe_v0(tc)?;
    h_pi_set(tc, "A", body)
}

/// `(builtinJust |-> BuiltinDataCons (hPi "A" tset (tv0 --> el (tMaybe v0))))`.
fn t_just(tc: &mut Tc<'_>) -> TCM<Type> {
    let head = t_v0(tc)?;
    let out = t_maybe_v0(tc)?;
    let body = arrow(tc, head, out);
    h_pi_set(tc, "A", body)
}

/// `tinteger = el primInteger`.
fn t_integer(tc: &mut Tc<'_>) -> TCM<Type> {
    t_el_builtin(tc, BuiltinId::BuiltinInteger)
}

/// `tnat --> tinteger`, the type both `INTEGERPOS` and `INTEGERNEGSUC` are
/// checked against.
fn t_nat_to_integer(tc: &mut Tc<'_>) -> TCM<Type> {
    let a = t_nat(tc)?;
    let b = t_integer(tc)?;
    Ok(arrow(tc, a, b))
}

/// ```haskell
/// runNamesT [] $
/// hPi' "la" (el $ cl primLevel) $ \ a ->
/// hPi' "lb" (el $ cl primLevel) $ \ b ->
/// nPi' "A" (sort . tmSort <$> a) $ \ bA ->
/// nPi' "B" (el' a bA --> (sort . tmSort <$> b)) $ \ bB ->
/// ((sort . tmSort) <$> (cl primLevelMax <@> a <@> b))
/// ```
///
/// i.e. `{la lb : Level} (A : Set la) (B : A → Set lb) → Set (la ⊔ lb)`.
///
/// Built with [`Build`] rather than the hand-rolled de Bruijn arithmetic above
/// it, for the reason that section's header gives: `la` is referred to at three
/// different depths here, and a level handle cannot silently mean a different
/// binder at a different depth.
fn t_sigma(tc: &mut Tc<'_>) -> TCM<Type> {
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("la", lvl, |b, la| {
        let lvl = t_level(b.tc)?;
        b.hpi("lb", lvl, |b, lb| {
            // `nPi' "A" (sort . tmSort <$> a)`
            let lav = b.var(la);
            let set_la = set_of_level(b, lav);
            b.npi("A", set_la, |b, ba| {
                // `nPi' "B" (el' a bA --> (sort . tmSort <$> b))`
                let lav = b.var(la);
                let bav = b.var(ba);
                let dom = b.el_at(lav, bav);
                let lbv = b.var(lb);
                let set_lb = set_of_level(b, lbv);
                let fam = b.arrow(dom, set_lb);
                b.npi("B", fam, |b, _bb| {
                    // `(sort . tmSort) <$> (cl primLevelMax <@> a <@> b)`
                    let lav = b.var(la);
                    let lbv = b.var(lb);
                    let m = level_max(b, lav, lbv)?;
                    Ok(set_of_level(b, m))
                })
            })
        })
    })
}

/* -------------------------------------------------------------------------- */
/* The verification hooks                                                     */
/* -------------------------------------------------------------------------- */

/// `const $ return ()`, and `verifyMax`'s `return ()`.
fn verify_nothing(_tc: &mut Tc<'_>, _v: crate::syntax_internal::TermId) -> TCM<()> {
    Ok(())
}

/// `verify'`: run `k` in a context of `names.len()` variables of type `Nat`.
///
/// Upstream: `addContext (xs, domFromArg $ defaultArg nat) $ f …`, with `xs`
/// outermost-first — so for `["n","m"]`, `m` is `var 0` and `n` is `var 1`.
/// `nat` is closed, so the same `Dom` serves every binder and there is nothing
/// to raise between them.
fn with_nat_vars<R>(
    tc: &mut Tc<'_>,
    names: &[&str],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let nat = t_nat(tc)?;
    let info = tc.st.terms.intern_arg_info(default_arg_info());
    let dom = tc.st.terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(nat.sort),
            value: nat.term,
        },
    );
    let entries: Vec<crate::monad::context::CxEntry> = names
        .iter()
        .map(|n| crate::monad::context::CxEntry {
            name: agda_utils::intern(n),
            dom,
        })
        .collect();
    tc.add_context_entries(&entries, k)
}

/// The equation checker `verify'` hands its continuation as `(==)`:
/// `noConstraints $ equalTerm nat x y`.
fn eq_nat(tc: &mut Tc<'_>, x: crate::syntax_internal::TermId, y: crate::syntax_internal::TermId) -> TCM<()> {
    let nat = t_nat(tc)?;
    crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_term(tc, nat, x, y))
}

/// `(===)`: the same at `Bool`.  Upstream's comment: "I put primBool here on
/// the inside since some Nat-builtins do not require Bool-builtins".
fn eq_bool(
    tc: &mut Tc<'_>,
    x: crate::syntax_internal::TermId,
    y: crate::syntax_internal::TermId,
) -> TCM<()> {
    let b = t_bool(tc)?;
    crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_term(tc, b, x, y))
}

/// `choice = foldr1 (\x y -> x `catchError` \_ -> y)`: the first alternative
/// that goes through, and the *last* one's error if none does.
///
/// Each alternative runs under an undo mark, because a half-run equation
/// leaves solved metas and posted constraints behind and the next alternative
/// must not see them.  Upstream relies on `catchError`'s own state rollback
/// for the same thing.
fn choice(tc: &mut Tc<'_>, alts: &[fn(&mut Tc<'_>) -> TCM<()>]) -> TCM<()> {
    let mut last = None;
    for (i, alt) in alts.iter().enumerate() {
        let mark = tc.st.undo_mark();
        match alt(tc) {
            Ok(()) => {
                tc.st.commit(mark);
                return Ok(());
            }
            Err(e) => {
                tc.st.rollback(mark);
                // A `NotImplemented` is this build being short a rule, not the
                // alternative being false, so it is propagated rather than
                // being silently turned into "try the next equation".
                if matches!(e, TCErr::NotImplemented(_)) {
                    return Err(e);
                }
                if i + 1 == alts.len() {
                    last = Some(e);
                }
            }
        }
    }
    Err(last.unwrap_or_else(|| {
        type_error("InvalidBuiltin", "no alternative verified".to_owned())
    }))
}

/// Apply a term to one visible argument: upstream's `apply1`/`@@`.
fn app1(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::TermId,
    x: crate::syntax_internal::TermId,
) -> crate::syntax_internal::TermId {
    let info = tc.st.terms.intern_arg_info(default_arg_info());
    crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        f,
        &[crate::syntax_internal::Elim::Apply(info, x)],
    )
}

/// `zero` and `suc` as `verify'` binds them: `primZero`, `primSuc`.
fn nat_zero(tc: &mut Tc<'_>) -> TCM<crate::syntax_internal::TermId> {
    get_builtin(tc, BuiltinId::BuiltinZero).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(
            BuiltinId::BuiltinZero,
        ))
    })
}

fn nat_suc(
    tc: &mut Tc<'_>,
    n: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    let s = get_builtin(tc, BuiltinId::BuiltinSuc).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(
            BuiltinId::BuiltinSuc,
        ))
    })?;
    Ok(app1(tc, s, n))
}

/// `var 0`, `var 1`, … inside a [`with_nat_vars`] scope.
fn nvar(tc: &mut Tc<'_>, i: u32) -> crate::syntax_internal::TermId {
    tc.st.terms.var(Tier::Scratch, i, &[])
}

// The term under verification, stashed so that the `fn`-pointer hooks --
// which cannot be closures -- can reach it.
//
// # Deviation from the Haskell original
//
// Upstream's `verifyPlus plus` closes over `plus`.  A `VerifyOf` is a plain
// `fn` pointer so that `BuiltinDescriptor` stays a plain table entry, so the
// operator is passed through this thread-local instead of being captured.  It
// is written and cleared within one call of `bind_builtin_info`, and every
// reader is a `verify_*` hook reached only from there, so there is no state to
// leak across declarations.
thread_local! {
    static VERIFYING: std::cell::Cell<Option<crate::syntax_internal::TermId>> =
        const { std::cell::Cell::new(None) };
}

fn op(tc: &Tc<'_>) -> TCM<crate::syntax_internal::TermId> {
    let _ = tc;
    VERIFYING
        .with(std::cell::Cell::get)
        .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())
}

/// ```haskell
/// verifyPlus plus = verify ["n","m"] $ \(@@) zero suc (==) (===) choice -> do
///   choice [ do n + zero  == n
///               n + suc m == suc (n + m)
///          , do suc n + m == suc (n + m)
///               zero  + m == m
///          ]
/// ```
fn verify_plus(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["n", "m"], |tc| {
        choice(tc, &[plus_on_second, plus_on_first])
    });
    VERIFYING.with(|c| c.set(None));
    r
}

fn op2(
    tc: &mut Tc<'_>,
    x: crate::syntax_internal::TermId,
    y: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    let f = op(tc)?;
    let fx = app1(tc, f, x);
    Ok(app1(tc, fx, y))
}

/// `n + zero == n` and `n + suc m == suc (n + m)`.
fn plus_on_second(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let z = nat_zero(tc)?;
    let lhs = op2(tc, n, z)?;
    eq_nat(tc, lhs, n)?;
    let sm = nat_suc(tc, m)?;
    let lhs = op2(tc, n, sm)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_suc(tc, nm)?;
    eq_nat(tc, lhs, rhs)
}

/// `suc n + m == suc (n + m)` and `zero + m == m`.
fn plus_on_first(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let sn = nat_suc(tc, n)?;
    let lhs = op2(tc, sn, m)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_suc(tc, nm)?;
    eq_nat(tc, lhs, rhs)?;
    let z = nat_zero(tc)?;
    let lhs = op2(tc, z, m)?;
    eq_nat(tc, lhs, m)
}

/// ```haskell
/// verifyMinus minus = verify ["n","m"] $ … -> do
///   zero  - zero  == zero
///   zero  - suc m == zero
///   suc n - zero  == suc n
///   suc n - suc m == (n - m)
/// ```
fn verify_minus(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["n", "m"], |tc| {
        let (m, n) = (nvar(tc, 0), nvar(tc, 1));
        let z = nat_zero(tc)?;
        let lhs = op2(tc, z, z)?;
        eq_nat(tc, lhs, z)?;
        let sm = nat_suc(tc, m)?;
        let lhs = op2(tc, z, sm)?;
        eq_nat(tc, lhs, z)?;
        let sn = nat_suc(tc, n)?;
        let lhs = op2(tc, sn, z)?;
        eq_nat(tc, lhs, sn)?;
        let lhs = op2(tc, sn, sm)?;
        let rhs = op2(tc, n, m)?;
        eq_nat(tc, lhs, rhs)
    });
    VERIFYING.with(|c| c.set(None));
    r
}

/// ```haskell
/// verifyTimes times = do
///   plus <- primNatPlus
///   verify ["n","m"] $ … -> choice
///     [ do n * zero == zero
///          choice [ n * suc m == n + (n * m), n * suc m == (n * m) + n ]
///     , do zero * n == zero
///          choice [ suc n * m == m + (n * m), suc n * m == (n * m) + m ]
///     ]
/// ```
fn verify_times(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["n", "m"], |tc| {
        choice(tc, &[times_on_second, times_on_first])
    });
    VERIFYING.with(|c| c.set(None));
    r
}

fn nat_plus2(
    tc: &mut Tc<'_>,
    x: crate::syntax_internal::TermId,
    y: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    let p = get_builtin(tc, BuiltinId::BuiltinNatPlus).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(
            BuiltinId::BuiltinNatPlus,
        ))
    })?;
    let px = app1(tc, p, x);
    Ok(app1(tc, px, y))
}

fn times_on_second(tc: &mut Tc<'_>) -> TCM<()> {
    let (_, n) = (nvar(tc, 0), nvar(tc, 1));
    let z = nat_zero(tc)?;
    let lhs = op2(tc, n, z)?;
    eq_nat(tc, lhs, z)?;
    choice(tc, &[times_second_left, times_second_right])
}

fn times_second_left(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let sm = nat_suc(tc, m)?;
    let lhs = op2(tc, n, sm)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_plus2(tc, n, nm)?;
    eq_nat(tc, lhs, rhs)
}

fn times_second_right(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let sm = nat_suc(tc, m)?;
    let lhs = op2(tc, n, sm)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_plus2(tc, nm, n)?;
    eq_nat(tc, lhs, rhs)
}

fn times_on_first(tc: &mut Tc<'_>) -> TCM<()> {
    let (_, n) = (nvar(tc, 0), nvar(tc, 1));
    let z = nat_zero(tc)?;
    let lhs = op2(tc, z, n)?;
    eq_nat(tc, lhs, z)?;
    choice(tc, &[times_first_left, times_first_right])
}

fn times_first_left(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let sn = nat_suc(tc, n)?;
    let lhs = op2(tc, sn, m)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_plus2(tc, m, nm)?;
    eq_nat(tc, lhs, rhs)
}

fn times_first_right(tc: &mut Tc<'_>) -> TCM<()> {
    let (m, n) = (nvar(tc, 0), nvar(tc, 1));
    let sn = nat_suc(tc, n)?;
    let lhs = op2(tc, sn, m)?;
    let nm = op2(tc, n, m)?;
    let rhs = nat_plus2(tc, nm, m)?;
    eq_nat(tc, lhs, rhs)
}

/// `aux k m n j` for the two `SucAux` primitives: `k = var 0`, `m = var 1`,
/// `n = var 2`, `j = var 3`, exactly as upstream names them.
fn aux4(
    tc: &mut Tc<'_>,
    k: crate::syntax_internal::TermId,
    m: crate::syntax_internal::TermId,
    n: crate::syntax_internal::TermId,
    j: crate::syntax_internal::TermId,
) -> TCM<crate::syntax_internal::TermId> {
    let f = op(tc)?;
    let f = app1(tc, f, k);
    let f = app1(tc, f, m);
    let f = app1(tc, f, n);
    Ok(app1(tc, f, j))
}

/// ```haskell
/// aux k m zero    j       == k
/// aux k m (suc n) zero    == aux (suc k) m n m
/// aux k m (suc n) (suc j) == aux k m n j
/// ```
///
/// # Deviation from the Haskell original
///
/// Upstream writes `verify ["k","m","n","j"]` and then `k = var 0`, which do
/// not agree: `addContext` puts the *last* name at index 0, as `verifyPlus`'s
/// own `["n","m"]`/`m = var 0` shows.  The names are display names on four
/// interchangeable `Nat` binders, so the equations checked are the same either
/// way; the list is reversed here so that the name at each index is the name
/// upstream's `let` gives it.
fn verify_div_suc_aux(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["j", "n", "m", "k"], |tc| {
        let (k, m, n, j) = (nvar(tc, 0), nvar(tc, 1), nvar(tc, 2), nvar(tc, 3));
        let z = nat_zero(tc)?;
        let lhs = aux4(tc, k, m, z, j)?;
        eq_nat(tc, lhs, k)?;
        let sn = nat_suc(tc, n)?;
        let lhs = aux4(tc, k, m, sn, z)?;
        let sk = nat_suc(tc, k)?;
        let rhs = aux4(tc, sk, m, n, m)?;
        eq_nat(tc, lhs, rhs)?;
        let sj = nat_suc(tc, j)?;
        let lhs = aux4(tc, k, m, sn, sj)?;
        let rhs = aux4(tc, k, m, n, j)?;
        eq_nat(tc, lhs, rhs)
    });
    VERIFYING.with(|c| c.set(None));
    r
}

/// ```haskell
/// aux k m zero    j       == k
/// aux k m (suc n) zero    == aux zero m n m
/// aux k m (suc n) (suc j) == aux (suc k) m n j
/// ```
fn verify_mod_suc_aux(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["j", "n", "m", "k"], |tc| {
        let (k, m, n, j) = (nvar(tc, 0), nvar(tc, 1), nvar(tc, 2), nvar(tc, 3));
        let z = nat_zero(tc)?;
        let lhs = aux4(tc, k, m, z, j)?;
        eq_nat(tc, lhs, k)?;
        let sn = nat_suc(tc, n)?;
        let lhs = aux4(tc, k, m, sn, z)?;
        let rhs = aux4(tc, z, m, n, m)?;
        eq_nat(tc, lhs, rhs)?;
        let sj = nat_suc(tc, j)?;
        let lhs = aux4(tc, k, m, sn, sj)?;
        let sk = nat_suc(tc, k)?;
        let rhs = aux4(tc, sk, m, n, j)?;
        eq_nat(tc, lhs, rhs)
    });
    VERIFYING.with(|c| c.set(None));
    r
}

/// ```haskell
/// (zero  == zero ) === true
/// (suc n == suc m) === (n == m)
/// (suc n == zero ) === false
/// (zero  == suc n) === false
/// ```
fn verify_equals(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["n", "m"], |tc| {
        let (m, n) = (nvar(tc, 0), nvar(tc, 1));
        let t = bool_con(tc, BuiltinId::BuiltinTrue)?;
        let f = bool_con(tc, BuiltinId::BuiltinFalse)?;
        let z = nat_zero(tc)?;
        let lhs = op2(tc, z, z)?;
        eq_bool(tc, lhs, t)?;
        let (sn, sm) = (nat_suc(tc, n)?, nat_suc(tc, m)?);
        let lhs = op2(tc, sn, sm)?;
        let rhs = op2(tc, n, m)?;
        eq_bool(tc, lhs, rhs)?;
        let lhs = op2(tc, sn, z)?;
        eq_bool(tc, lhs, f)?;
        let lhs = op2(tc, z, sn)?;
        eq_bool(tc, lhs, f)
    });
    VERIFYING.with(|c| c.set(None));
    r
}

/// ```haskell
/// (n     < zero)  === false
/// (suc n < suc m) === (n < m)
/// (zero  < suc m) === true
/// ```
fn verify_less(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    VERIFYING.with(|c| c.set(Some(v)));
    let r = with_nat_vars(tc, &["n", "m"], |tc| {
        let (m, n) = (nvar(tc, 0), nvar(tc, 1));
        let t = bool_con(tc, BuiltinId::BuiltinTrue)?;
        let f = bool_con(tc, BuiltinId::BuiltinFalse)?;
        let z = nat_zero(tc)?;
        let lhs = op2(tc, n, z)?;
        eq_bool(tc, lhs, f)?;
        let (sn, sm) = (nat_suc(tc, n)?, nat_suc(tc, m)?);
        let lhs = op2(tc, sn, sm)?;
        let rhs = op2(tc, n, m)?;
        eq_bool(tc, lhs, rhs)?;
        let lhs = op2(tc, z, sm)?;
        eq_bool(tc, lhs, t)
    });
    VERIFYING.with(|c| c.set(None));
    r
}

/// `primTrue` / `primFalse`.
fn bool_con(tc: &mut Tc<'_>, b: BuiltinId) -> TCM<crate::syntax_internal::TermId> {
    get_builtin(tc, b).ok_or_else(|| {
        TCErr::from(crate::monad::builtin::BuiltinError::NoBindingForBuiltin(b))
    })
}

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// The `TypeError` constructors this module raises; see the module header on
/// why they render through `GenericError`.
fn type_error(name: &str, msg: String) -> TCErr {
    TCErr::TypeError(Box::new(TypeErrorData {
        call: None,
        range: RangeId::NONE,
        context: ContextId::EMPTY,
        checkpoint: CheckpointId::ROOT,
        site: 0,
        kind: TypeError::GenericError(format!("{name}: {msg}").into_boxed_str()),
    }))
}

/// `BuiltinMustBeDef`, `BuiltinMustBeFunction`, `BuiltinMustBePostulate`,
/// `BuiltinMustBeConstructor` — one shape, four names.
pub(crate) fn builtin_must_be(name: &'static str, b: BuiltinId, what: &str) -> TCErr {
    type_error(
        name,
        format!("The argument to BUILTIN {} must be {what}", b.get_builtin_id()),
    )
}

/// `BuiltinInParameterisedModule`.
fn in_parameterised_module(b: BuiltinId) -> TCErr {
    type_error(
        "BuiltinInParameterisedModule",
        format!(
            "The BUILTIN pragma cannot appear inside a parameterised module \
             (BUILTIN {})",
            b.get_builtin_id()
        ),
    )
}

/// `applyRelevanceToContext rel = applyModalityToContext (setRelevance rel unitModality)`.
///
/// Not in [`crate::rules::modality`] because it has exactly one caller and
/// upstream defines it as this one composition; when a second caller appears
/// it moves there.
fn apply_relevance_to_context<R>(
    tc: &mut Tc<'_>,
    rel: Relevance,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let m = common::Modality {
        relevance: rel,
        ..common::unit_modality()
    };
    crate::rules::modality::apply_modality_to_context(tc, &m, k)
}

/* -------------------------------------------------------------------------- */
/* isUntypedBuiltin                                                           */
/* -------------------------------------------------------------------------- */

/// `isUntypedBuiltin`: the three builtins that have no Agda type at all, so
/// there is nothing for `bindBuiltinInfo` to check them against.
#[must_use]
pub fn is_untyped_builtin(b: BuiltinId) -> bool {
    matches!(
        b,
        BuiltinId::BuiltinFromNat | BuiltinId::BuiltinFromNeg | BuiltinId::BuiltinFromString
    )
}

/// `bindUntypedBuiltin`.
///
/// Upstream binds `Def (anameName x) []` for an unambiguous `DefinedName` or
/// single `FieldName`, and errors otherwise.  The binding is read only by
/// `Rules/Term.hs`'s literal overloading, which is unported — but binding it
/// is still right, because the table is what an interface carries and because
/// `bindBuiltinName` is what rejects a *duplicate* `FROMNAT`.
pub fn bind_untyped_builtin(tc: &mut Tc<'_>, b: BuiltinId, x: &ResolvedName) -> TCM<()> {
    let q = match x {
        ResolvedName::DefinedName(_, d, a::Suffix::NoSuffix) => d.name.clone(),
        ResolvedName::FieldName(xs) if xs.len() == 1 => xs[0].name.clone(),
        _ => return Err(builtin_must_be("BuiltinMustBeDef", b, "a defined name")),
    };
    let qid = tc.st.terms.intern_qname(q);
    let v = tc.st.terms.def(Tier::Scratch, qid, &[]);
    bind_builtin_name(tc, b, v)
}

/* -------------------------------------------------------------------------- */
/* bindBuiltin                                                                */
/* -------------------------------------------------------------------------- */

/// `bindBuiltin b x`: a `{-# BUILTIN b x #-}` whose `x` has its own
/// declaration.
///
/// # The parameterised-module check
///
/// Upstream refuses unless the context is empty *and* every candidate name
/// lives in a parameter-free module (issue #2824), because the builtin table
/// stores a closed `Term` and a name from inside a section is not closed.  A
/// name that passes is bound `inTopContext`, as upstream.
pub fn bind_builtin(tc: &mut Tc<'_>, b: BuiltinId, x: &ResolvedName) -> TCM<()> {
    if tc.env.context.len() != 0 {
        // `Rules/Builtin.hs:884-901` (issue #2824): the error only when a
        // candidate is a variable or suffixed/unknown name, or lives in a
        // module with a section telescope.  Otherwise it is bound
        // `inTopContext` below (`test/Succeed/Issue2824Nat`).
        let xs: Vec<&agda_syntax::abstract_syntax::name::AbstractName> = match x {
            ResolvedName::DefinedName(_, d, a::Suffix::NoSuffix) => vec![&**d],
            ResolvedName::FieldName(xs) => xs.iter().collect(),
            ResolvedName::ConstructorName(_, xs) => xs.iter().collect(),
            _ => return Err(in_parameterised_module(b)),
        };
        let parameterised = xs.iter().any(|an| {
            let m = tc.st.side.intern_module(an.name.module_name.clone());
            !tc.st.lookup_section(m).entries.is_empty()
        });
        if parameterised {
            return Err(in_parameterised_module(b));
        }
    }
    // "Since the name was define in a parameter-free context, we can switch
    // to the empty context.  (And we should!)": `inTopContext $ do …`.
    tc.in_top_context(|tc| bind_builtin_top(tc, b, x))
}

/// The `inTopContext` body of `bindBuiltin` (`Rules/Builtin.hs:903-…`).
fn bind_builtin_top(tc: &mut Tc<'_>, b: BuiltinId, x: &ResolvedName) -> TCM<()> {
    // The `if |` chain of `bindBuiltin`.  `EQUALITY` is the one arm of it that
    // is ported; the rest name builtins this table does not carry — `REFL`,
    // `ZERO`, `SUC`, `NIL`, `CONS` warn and rebind, `INFINITY`, `SHARP` and
    // `FLAT` go through `Rules/Builtin/Coinduction.hs` — so they are refused by
    // falling through to `find_builtin_info`'s `None`.
    //
    // (`ZERO` and `SUC` reaching here at all is a *deprecated* spelling:
    // upstream warns `OldBuiltin` and rebinds through `NATURAL`.  This port
    // binds them from `NATURAL` in `bind_builtin_data` like upstream does, and
    // refuses the deprecated pragma rather than emitting a warning it has no
    // catalogue entry for.)
    // `Rules/Builtin.hs:905-909`: these only warn `OldBuiltin` (and bind
    // nothing).  Falling through bound them a second time, which raised
    // `DuplicateBuiltinBinding` on `test/Succeed/BuiltinSucWarning`.
    if matches!(
        b,
        BuiltinId::BuiltinRefl
            | BuiltinId::BuiltinZero
            | BuiltinId::BuiltinSuc
            | BuiltinId::BuiltinNil
            | BuiltinId::BuiltinCons
    ) {
        return Err(TCErr::NotImplemented(
            "a deprecated BUILTIN (REFL/ZERO/SUC/NIL/CONS), which upstream only \
             warns OldBuiltin about; the warning is not ported",
        ));
    }
    if b == BuiltinId::BuiltinEquality {
        return bind_builtin_equality(tc, x);
    }
    // `(builtinRewrite |-> BuiltinUnknown Nothing verifyBuiltinRewrite)`
    // (`Rules/Builtin.hs:274`), dispatched by name rather than through the
    // descriptor table; see [`bind_builtin_rewrite`].
    if b == BuiltinId::BuiltinRewrite {
        return bind_builtin_rewrite(tc, x);
    }
    // `| b == builtinInf -> bindBuiltinInf x`, and `SHARP`, `FLAT`
    // (`Rules/Builtin.hs:910-912`).
    match b {
        BuiltinId::BuiltinInf => return crate::rules::coinduction::bind_builtin_inf(tc, x),
        BuiltinId::BuiltinSharp => return crate::rules::coinduction::bind_builtin_sharp(tc, x),
        BuiltinId::BuiltinFlat => return crate::rules::coinduction::bind_builtin_flat(tc, x),
        _ => {}
    }
    let Some(desc) = find_builtin_info(b) else {
        return Err(TCErr::NotImplemented(
            "this BUILTIN (Rules/Builtin.hs coreBuiltins has no entry ported for it)",
        ));
    };
    let Some(e) = a::resolved_name_to_expr(x) else {
        return Err(builtin_must_be("BuiltinMustBeDef", b, "a defined name"));
    };
    bind_builtin_info(tc, b, desc, &e)
}

/// `BUILTIN REWRITE`: the `BuiltinUnknown Nothing verifyBuiltinRewrite` arm of
/// `bindBuiltinInfo` (`Rules/Builtin.hs:860-868`), the only one with
/// `mt = Nothing`.
///
/// ```haskell
/// BuiltinUnknown mt f -> do
///   (v, t) <- caseMaybe mt (inferExpr e) $ …
///   f v t
///   if | s == builtinRewrite -> runMaybeT (getQNameFromTerm v) >>= \case
///         Nothing -> typeError $ InvalidBuiltin "Invalid rewrite relation"
///         Just q  -> bindBuiltinRewriteRelation q
/// ```
///
/// # Deviation from the Haskell original
///
/// `BuiltinDescriptor` cannot carry a `Nothing` type (see its `Unknown`
/// variant), so this is a named function rather than a table row.  The hook is
/// [`verify_builtin_rewrite`], ported in full, so the name is constrained
/// exactly as upstream constrains it.  Binding the relation adds nothing to
/// the signature's rule table; only a `REWRITE` pragma does that.
fn bind_builtin_rewrite(tc: &mut Tc<'_>, x: &ResolvedName) -> TCM<()> {
    let b = BuiltinId::BuiltinRewrite;
    let Some(e) = a::resolved_name_to_expr(x) else {
        return Err(builtin_must_be("BuiltinMustBeDef", b, "a defined name"));
    };
    let (v, t) = term::infer_expr(tc, &e)?;
    verify_builtin_rewrite(tc, &x.to_string(), t)?;
    let Some(q) = get_qname_from_term(tc, v)? else {
        return Err(type_error("InvalidBuiltin", "Invalid rewrite relation".to_owned()));
    };
    crate::monad::builtin::bind_builtin_rewrite_relation(tc, q);
    Ok(())
}

/// `verifyBuiltinRewrite` (`Rewriting.hs:103`): the type must be
/// `Δ → (lhs : A) → (rhs : B) → Set ℓ`, the final two arguments visible.
///
/// ```haskell
/// verifyBuiltinRewrite v t = do
///   caseMaybeM (relView t)
///     (typeError $ IncorrectTypeForRewriteRelation v ShouldAcceptAtLeastTwoArguments) $
///     \ (RelView tel delta a b core) -> do
///     unless (visible a && visible b) $ typeError $ IncorrectTypeForRewriteRelation v FinalTwoArgumentsNotVisible
///     case unEl core of
///       Sort{}   -> return ()
///       Con{}    -> __IMPOSSIBLE__
///       Level{}  -> __IMPOSSIBLE__
///       Lam{}    -> __IMPOSSIBLE__
///       Pi{}     -> __IMPOSSIBLE__
///       _ -> typeError $ IncorrectTypeForRewriteRelation v (TypeDoesNotEndInSort core tel)
/// ```
///
/// `relView` is `telView` (reducing at every step) split at `n - 2`.  The
/// four `__IMPOSSIBLE__`s are rejections here, not panics: a rejection is the
/// safe answer to a claim about code this function does not own.
pub(crate) fn verify_builtin_rewrite(tc: &mut Tc<'_>, v: &str, t: Type) -> TCM<()> {
    let wrong = |why: &str| {
        type_error(
            "IncorrectTypeForRewriteRelation",
            format!("{v}  does not have the right type for a rewriting relation\n{why}"),
        )
    };
    let (tel, core) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
    let n = tel.entries.len();
    if n < 2 {
        return Err(wrong("because it should accept at least two arguments"));
    }
    let visible = |tc: &Tc<'_>, i: usize| {
        let d = tc.st.terms.dom(tel.entries[i].dom);
        tc.st.terms.arg_info(d.info).hiding == common::Hiding::NotHidden
    };
    if !(visible(tc, n - 2) && visible(tc, n - 1)) {
        return Err(wrong("because its two final arguments are not both visible."));
    }
    match tc.st.terms.view(core.term) {
        crate::syntax_internal::Term::Sort(_) => Ok(()),
        crate::syntax_internal::Term::Con(..)
        | crate::syntax_internal::Term::Level(_)
        | crate::syntax_internal::Term::Lam(..)
        | crate::syntax_internal::Term::Pi(..) => Err(TCErr::NotImplemented(
            "verifyBuiltinRewrite: a relation whose target is a Con, Level, Lam or Pi \
             (Rewriting.hs:110-113 __IMPOSSIBLE__)",
        )),
        _ => Err(wrong("because its type does not end in a sort")),
    }
}

/// `getQNameFromTerm` (`Primitive/Base.hs:213`), iterative on the `Lam` arm.
///
/// ```haskell
/// getQNameFromTerm v = do
///     v <- reduce v
///     case unSpine v of
///       Def x _   -> return x
///       Con x _ _ -> return $ conName x
///       Lam _ b   -> getQNameFromTerm $ unAbs b
///       _ -> mzero
/// ```
pub(crate) fn get_qname_from_term(
    tc: &mut Tc<'_>,
    mut v: crate::syntax_internal::TermId,
) -> TCM<Option<QNameId>> {
    loop {
        let r = crate::reduce::reduce(tc, v)?;
        let r = crate::reflection::quote::un_spine(tc, r);
        match tc.st.terms.view(r) {
            // Upstream's `reduce` turns a partially applied function whose
            // case tree reaches a `Done` leaf into a lambda
            // (`CompiledClause/Match.hs:87`), and the `Lam` arm then finds no
            // name (`Fail/Issue6011`: `P A B = A` is `Invalid rewrite
            // relation`).  This port's batch `reduce` leaves such a term stuck
            // instead (see `reduce.rs`'s `finish_top_done_lambda`), so an
            // under-applied function cannot be told apart here from one that
            // is genuinely stuck.  Refuse rather than return its name.
            crate::syntax_internal::Term::Def(x, _) => {
                let n = tc.st.terms.spine(r).len();
                let under_applied = tc.st.def_id(x).and_then(|d| tc.st.definition(d)).is_some_and(
                    |def| match &def.the_def {
                        crate::monad::state::Defn::Function(fd) => {
                            fd.clauses.iter().any(|cl| cl.named_pats.len() > n)
                        }
                        _ => false,
                    },
                );
                if under_applied {
                    return Err(TCErr::NotImplemented(
                        "getQNameFromTerm on a partially applied function (upstream's reduce \
                         may turn it into a lambda; CompiledClause/Match.hs:87)",
                    ));
                }
                return Ok(Some(x));
            }
            crate::syntax_internal::Term::Con(c, _, _) => {
                return Ok(Some(tc.st.terms.con_head(c).name))
            }
            crate::syntax_internal::Term::Lam(_, b) => v = b.body,
            _ => return Ok(None),
        }
    }
}

/// `bindBuiltinEquality`: bind `BUILTIN EQUALITY` **and** `BUILTIN REFL`.
///
/// Not a `coreBuiltins` entry upstream either — `bindBuiltin`'s `if |` chain
/// calls it directly, because the type of an equality cannot be written down in
/// advance (it is whatever the user's `data _≡_` says) and has to be *checked
/// structurally* instead:
///
/// ```haskell
/// (v, _t) <- inferExpr (A.nameToExpr x)
/// (eq, def) <- inductiveCheck builtinEquality 1 v
/// Datatype{ dataCons = [c] } <- theDef def
/// TelV conTel conCore <- telView $ defType cdef
/// ts <- reduce $ map (unEl . snd . unDom) $ drop (conPars …) $ telToList conTel
/// unless (length ts <= 1)                      wrongRefl
/// unless (all ((Just 0 ==) . deBruijnView) ts) wrongRefl
/// Def _ es <- unEl conCore
/// (a, b) <- reduce $ last2 (map unArg (mustAllApplyElims es))
/// unless (deBruijnView a == Just 0) wrongRefl
/// unless (deBruijnView b == Just 0) wrongRefl
/// ```
///
/// i.e. *the constructor must be `refl : x ≡ x`*: after the parameters it takes
/// at most one argument, that argument is the variable just bound, and the two
/// arguments of its target are the same variable.  **That check is the whole
/// reason this is ported rather than approximated**: `REFL` bound to a
/// constructor that is not reflexivity would make `subst` unsound everywhere
/// it is used.
///
/// # Deviation from the Haskell original
///
/// * Upstream builds `Con (ConHead c IsData Inductive []) ConOSystem []` from
///   scratch.  The port reuses the constructor's own `conSrcCon`, which is the
///   same `ConHead` with its field list already correct.
/// * Upstream's two `__IMPOSSIBLE__`s (a non-`Def` constructor target, and
///   fewer than two arguments to it) are errors here, for the reason the
///   module header gives for the `BuiltinSort` arm: "unreachable" is a claim
///   about code this function does not own.
fn bind_builtin_equality(tc: &mut Tc<'_>, x: &ResolvedName) -> TCM<()> {
    let b = BuiltinId::BuiltinEquality;
    let wrong_refl = || {
        type_error(
            "InvalidBuiltin",
            "Wrong type of constructor of BUILTIN EQUALITY".to_owned(),
        )
    };
    let Some(e) = a::resolved_name_to_expr(x) else {
        return Err(builtin_must_be("BuiltinMustBeDef", b, "a defined name"));
    };
    let (v, _t) = term::infer_expr(tc, &e)?;
    let eq = inductive_check(tc, b, 1, v)?;
    let d = tc.st.def_id(eq).ok_or_else(wrong_refl)?;

    // ```haskell
    // -- Check that the type is the type of a polymorphic relation, i.e.,
    // -- Γ → (A : Set _) → A → A → Set _
    // TelV eqTel eqCore <- telView $ defType def
    // let no = typeError $ InvalidBuiltin
    //            "The type of BUILTIN EQUALITY must be a polymorphic relation"
    // unless (isJust $ isSort $ unEl eqCore) __IMPOSSIBLE__
    // unless (natSize eqTel >= 3) no
    // let (a, b) = fromMaybe __IMPOSSIBLE__ $ last2 $ telToList eqTel
    // [a,b] <- reduce $ map' (unEl . snd . unDom) [a,b]
    // unless (deBruijnView a == Just 0) no
    // unless (deBruijnView b == Just 1) no
    // ```
    //
    // This block was missing, and it is the whole of "polymorphic": without it
    // a *monomorphic* equality — `data _≡_ (x : A) : A → Set` for a fixed `A`,
    // which has a two-entry telescope and whose last two domains are `A` and
    // `A` rather than `@0` and `@1` — binds as `BUILTIN EQUALITY` and the
    // module is accepted.  `~/agda/test/Fail/Issue2386MonomorphicEquality` is
    // exactly that file and `agda` 2.9.0 rejects it with `[InvalidBuiltin]`.
    //
    // Upstream's `isSort` assertion is an `__IMPOSSIBLE__` ("the target is a
    // sort since eq is a data type") and is not reproduced: `inductive_check`
    // above has already established that `eq` names a `Defn::Datatype`, which
    // is the fact that makes it impossible, and this port's rule is that
    // "unreachable" is not a claim to make about code this function does not
    // own — so the two positive checks below are done and the assertion is
    // left out rather than turned into a refusal of something upstream accepts.
    {
        let eq_ty = tc.st.definition(d).ok_or_else(wrong_refl)?.ty.get();
        let (eq_tel, _eq_core) = crate::telescope::tele_view(&mut tc.st.terms, eq_ty);
        let no = || {
            type_error(
                "InvalidBuiltin",
                "The type of BUILTIN EQUALITY must be a polymorphic relation".to_owned(),
            )
        };
        let [.., da, db] = eq_tel.entries.as_slice() else {
            return Err(no());
        };
        if eq_tel.entries.len() < 3 {
            return Err(no());
        }
        let (da, db) = (da.dom, db.dom);
        let ta = term::dom_type(tc, da);
        let ta = crate::reduce::reduce(tc, ta.term)?;
        if de_bruijn_view(tc, ta) != Some(0) {
            return Err(no());
        }
        let tb = term::dom_type(tc, db);
        let tb = crate::reduce::reduce(tc, tb.term)?;
        if de_bruijn_view(tc, tb) != Some(1) {
            return Err(no());
        }
    }

    let Some(Defn::Datatype(dt)) = crate::opacity::visible_def(tc.st, &tc.env, d).map(|def| def.the_def.clone()) else {
        return Err(type_error(
            "InvalidBuiltin",
            "Builtin EQUALITY must be a data type with a single constructor".to_owned(),
        ));
    };
    let [c] = dt.cons.as_ref() else {
        return Err(type_error(
            "InvalidBuiltin",
            "Builtin EQUALITY must be a data type with a single constructor".to_owned(),
        ));
    };
    let c = *c;
    bind_builtin_name(tc, b, v)?;

    let cd = tc.st.def_id(c).ok_or_else(wrong_refl)?;
    let (n_pars, src_con, con_ty) = {
        let def = tc.st.definition(cd).ok_or_else(wrong_refl)?;
        let ty = def.ty.get();
        match &def.the_def {
            Defn::Constructor(cdd) => (cdd.n_pars as usize, cdd.src_con, ty),
            _ => return Err(wrong_refl()),
        }
    };

    // `TelV conTel conCore <- telView $ defType cdef`.
    let (con_tel, con_core) = crate::telescope::tele_view(&mut tc.st.terms, con_ty);
    // `drop (conPars …) $ telToList conTel`, then `unEl . snd . unDom`.
    let doms: Vec<_> = con_tel.entries.iter().skip(n_pars).map(|e| e.dom).collect();
    if doms.len() > 1 {
        return Err(wrong_refl());
    }
    for dom in doms {
        let t = term::dom_type(tc, dom);
        let t = crate::reduce::reduce(tc, t.term)?;
        if de_bruijn_view(tc, t) != Some(0) {
            return Err(wrong_refl());
        }
    }

    // `case unEl conCore of Def _ es -> …`.
    let core = crate::reduce::reduce(tc, con_core.term)?;
    let crate::syntax_internal::Term::Def(_, es) = tc.st.terms.view(core) else {
        return Err(wrong_refl());
    };
    let _ = es;
    let args: Vec<_> = tc
        .st
        .terms
        .spine(core)
        .iter()
        .filter_map(|el| el.is_apply())
        .collect();
    let [.., a, b2] = args.as_slice() else {
        return Err(wrong_refl());
    };
    let (a, b2) = (*a, *b2);
    let a = crate::reduce::reduce(tc, a)?;
    let b2 = crate::reduce::reduce(tc, b2)?;
    if de_bruijn_view(tc, a) != Some(0) || de_bruijn_view(tc, b2) != Some(0) {
        return Err(wrong_refl());
    }

    let refl = tc.st.terms.con(
        Tier::Scratch,
        src_con,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[],
    );
    bind_builtin_name(tc, BuiltinId::BuiltinRefl, refl)
}

/// `deBruijnView`: `Var i []` and nothing else.
fn de_bruijn_view(tc: &Tc<'_>, t: crate::syntax_internal::TermId) -> Option<u32> {
    match tc.st.terms.term(t) {
        crate::syntax_internal::Term::Var(i, _) if tc.st.terms.spine(t).is_empty() => Some(i),
        _ => None,
    }
}

/// `bindBuiltinInfo`, for the descriptors [`find_builtin_info`] can produce.
fn bind_builtin_info(
    tc: &mut Tc<'_>,
    b: BuiltinId,
    desc: BuiltinDescriptor,
    e: &a::Expr,
) -> TCM<()> {
    match desc {
        // `BuiltinSort{} -> __IMPOSSIBLE__ -- always a "BuiltinNoDef"`.
        //
        // Reachable here only if a user writes `{-# BUILTIN TYPE X #-}` for an
        // `X` that already exists: the scope checker then drops the existing
        // definition and emits a `BuiltinNoDefPragma`, so this arm stays
        // unreachable.  It is an error rather than a panic because
        // "unreachable" is a claim about another crate.
        BuiltinDescriptor::Sort(_) => Err(type_error(
            "InvalidBuiltin",
            format!(
                "BUILTIN {} declares its own name and must not be given one",
                b.get_builtin_id()
            ),
        )),

        // ```haskell
        // BuiltinPostulate rel t -> do
        //   t' <- t
        //   v <- applyRelevanceToContext rel $ checkExpr e t'
        //   case e of
        //     A.Def q | Axiom{} <- theDef (getConstInfo q) -> bindBuiltinName s v
        //     _ -> typeError $ BuiltinMustBePostulate s
        // ```
        BuiltinDescriptor::Postulate(rel, mk) => {
            let t = mk(tc)?;
            let v = apply_relevance_to_context(tc, rel, |tc| term::check_expr(tc, e, t))?;
            let q = def_head(tc, e)
                .ok_or_else(|| builtin_must_be("BuiltinMustBePostulate", b, "a postulate"))?;
            let is_axiom = tc
                .st
                .def_id(q)
                .and_then(|d| tc.st.definition(d))
                .is_some_and(|d| matches!(d.the_def, Defn::Axiom { .. }));
            if !is_axiom {
                return Err(builtin_must_be("BuiltinMustBePostulate", b, "a postulate"));
            }
            // `builtinSizeHook s q t'` (`Rules/Builtin.hs:849`).
            crate::sized_types::builtin_size_hook(tc, b, q);
            // `when (s == builtinLevel) $ setConstTranspAxiom q >> …` and the
            // same for `CHAR`, `STRING`, `FLOAT` and `WORD64`
            // (`Rules/Builtin.hs:851-855`).  The flag is read by
            // `primTransHComp` (`Primitive/Cubical.hs:580`): `transp` over the
            // type is the identity.
            if matches!(
                b,
                BuiltinId::BuiltinLevel
                    | BuiltinId::BuiltinChar
                    | BuiltinId::BuiltinString
                    | BuiltinId::BuiltinFloat
                    | BuiltinId::BuiltinWord64
            ) {
                if let Some(d) = tc.st.def_id(q) {
                    tc.st.patch_defn(
                        d,
                        crate::monad::state::DefnPatch::AxiomConstTransp(true),
                    );
                }
            }
            // `when (s == builtinPathP) $ builtinPathPHook q`.
            if b == BuiltinId::BuiltinPathP {
                path_p_hook(tc, q)?;
            }
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // BuiltinUnknown mt f -> do
        //   (v, t) <- caseMaybe mt (inferExpr e) $ \ tcmt -> do
        //     t <- tcmt
        //     (,t) <$> checkExpr e t
        //   f v t
        //   if | s == builtinRewrite -> …
        //      | otherwise           -> bindBuiltinName s v
        // ```
        //
        // `mt` is always `Just` here (see `BuiltinDescriptor::Unknown`), `f` is
        // always the trivial hook, and `builtinRewrite` — the one name that
        // takes the other branch — is not in this table, so what is left is
        // check-then-bind.  In particular there is **no** `A.Def q` shape check:
        // upstream binds the term it checked, whatever it is, which is what
        // "builtin of any kind" means.
        BuiltinDescriptor::Unknown(mk) => {
            let t = mk(tc)?;
            let v = term::check_expr(tc, e, t)?;
            bind_builtin_name(tc, b, v)
        }
        // The same, with `f v t` run before the bind.
        BuiltinDescriptor::UnknownVerified(mk, f) => {
            let t = mk(tc)?;
            let v = term::check_expr(tc, e, t)?;
            f(tc, v, t)?;
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // BuiltinPrim pfname axioms -> case e of
        //   A.Def qx -> do
        //     PrimImpl t pf <- lookupPrimitiveFunction pfname
        //     v <- checkExpr e t
        //     axioms v
        //     bindPrimitive pfname $ pf { primFunName = qx }
        //     addConstant qx $ info { theDef = Primitive{…} }
        //     bindBuiltinName s v
        //   _ -> typeError $ BuiltinMustBeFunction s
        // ```
        //
        // The `Primitive` `Defn` keeps the existing definition's clauses,
        // inverse and compiled tree, as upstream does.
        //
        // This comment used to continue "in practice they are empty — the name
        // is a `postulate` — so the rewrite changes the *classification* of the
        // definition and nothing it reduces to".  **That is false**, and it is
        // the sentence rather than the code that was the bug: the two things
        // this arm now has to carry across, [`PrimitiveData::covered`] and
        // [`PrimitiveData::terminates`], both exist because
        // `Agda/Builtin/Nat.agda`'s `_+_`, `_-_`, `_*_`, `_==_`, `_<_`,
        // `div-helper` and `mod-helper` arrive here as `Defn::Function`s with
        // two or three real clauses apiece and a compiled case tree, all of it
        // already coverage- and termination-checked.  `{-# BUILTIN NATPLUS #-}`
        // over a `postulate` is the *other* shape, and it is the one that takes
        // the `Defn::Axiom` arm below.  See the module header on why no
        // implementation is attached.
        BuiltinDescriptor::Prim(p, mk, axioms) => {
            let t = mk(tc)?;
            let v = term::check_expr(tc, e, t)?;
            axioms(tc, v)?;
            let q = def_head(tc, e)
                .ok_or_else(|| builtin_must_be("BuiltinMustBeFunction", b, "a function"))?;
            let Some(d) = tc.st.def_id(q) else {
                return Err(builtin_must_be("BuiltinMustBeFunction", b, "a function"));
            };
            // `covered` is [`PrimitiveData::covered`]: the coverage evidence
            // the definition being *reclassified* already carried, carried
            // across with the very clause list it is about.
            //
            // Two things make it a fact rather than an assertion, and both are
            // load-bearing:
            //
            // * It is read off the definition in the same `match` that reads
            //   `clauses`, so the flag and the clauses cannot come apart.
            // * For a `Defn::Function` the evidence is `funCompiled`, which
            //   `compiled_clause::compile_definition` writes only after
            //   `compile_clauses` returned `Ok`, and `compile_clauses` runs
            //   `coverage::coverage_check` first and propagates everything but
            //   `Covered`. That is *exactly* the test `agda-cli`'s coverage
            //   audit already makes of a live non-copy `Defn::Function`; this
            //   is not a new leap of faith, it is the same one recorded one
            //   microsecond before the `Defn` changes shape.
            //
            //   `def.copy` is excluded for the reason that audit excludes it:
            //   `monad::signature::add_constant` compiles a copy's clause with
            //   `CoverageCheck::Skip`, so `funCompiled` says nothing about a
            //   copy.
            //
            // An `Axiom` source has no clauses, so `false` costs nothing; a
            // `Primitive` source (a second `BUILTIN` for a name already
            // rewritten) carries whatever the first rewrite established.
            // `terminates` is [`PrimitiveData::terminates`], and it is the same
            // move made about the *other* post-pass.  The evidence a
            // `Defn::Function` carries that the termination checker ran over
            // this clause list is the `ClauseRecursive` stamp on every clause:
            // `rules::def` builds each clause `MaybeRecursive`, and only
            // `termination::rec_check`'s `mark_recursive` / `mark_non_recursive`
            // overwrite it, after the size-change analysis has run.
            // `funTerminates` is *not* the evidence — `rules::def` writes
            // `Some(true)` into it unconditionally — so it is consulted only to
            // reject `Some(false)`, which is a recorded failure and can only
            // have come from a real run.  That is byte for byte the test
            // `agda-cli`'s `typecheck::audit`'s `termination_ran` already makes
            // of a live non-copy `Defn::Function`; this is the same reading
            // recorded one microsecond before the `Defn` changes shape, not a
            // new one.
            //
            // `def.copy` is excluded for the reason that audit excludes it:
            // `monad::signature::copy_def_` stamps a copy's synthesised clause
            // `NotRecursive` as a literal, so the stamp says nothing about a
            // copy.
            let (clauses, inv, compiled, abstr, opaque, covered, terminates) = {
                // `getConstInfo`: an `abstract` function hidden here is an
                // `AbstractDefn`, which is not a function.
                let def = crate::opacity::visible_def(tc.st, &tc.env, d)
                    .ok_or_else(|| builtin_must_be("BuiltinMustBeFunction", b, "a function"))?;
                let copy = def.copy;
                match &def.the_def {
                    Defn::Axiom { .. } => (
                        Box::new([]) as Box<[_]>,
                        crate::injectivity::FunctionInverse::NotInjective,
                        None,
                        IsAbstract::ConcreteDef,
                        IsOpaque::TransparentDef,
                        false,
                        false,
                    ),
                    // `inv = defInverse info` → `primInv = inv`
                    // (`Rules/Builtin.hs:819,828`).  This used to be `None`,
                    // so `_+_` was never inverted once bound to NATPLUS
                    // (`Cubical.Data.Nat.Properties`' `inj-m+`).
                    Defn::Function(fd) => (
                        fd.clauses.clone(),
                        fd.inv.clone(),
                        fd.compiled,
                        fd.abstr,
                        fd.opaque,
                        fd.compiled.is_some() && !copy,
                        !copy
                            && fd.terminates != Some(false)
                            && !fd.clauses.is_empty()
                            && fd.clauses.iter().all(|c| {
                                c.recursive != crate::syntax_internal::ClauseRecursive::MaybeRecursive
                            }),
                    ),
                    Defn::Primitive(pd) => (
                        pd.clauses.clone(),
                        pd.inv.clone(),
                        pd.compiled,
                        pd.abstr,
                        pd.opaque,
                        pd.covered && !copy,
                        pd.terminates && !copy,
                    ),
                    _ => return Err(builtin_must_be("BuiltinMustBeFunction", b, "a function")),
                }
            };
            bind_primitive(tc, p, PrimFun::new(q, 0))?;
            tc.st.patch_defn(
                d,
                DefnPatch::TheDef(Box::new(Defn::Primitive(Box::new(PrimitiveData {
                    abstr,
                    name: agda_utils::intern(p.get_builtin_id()),
                    clauses,
                    inv,
                    compiled,
                    opaque,
                    covered,
                    terminates,
                })))),
            );
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // BuiltinData t cs -> do
        //   v <- checkExpr e =<< t
        //   unless (s == builtinUnit) $ void $ inductiveCheck s (length cs) v
        //   if | s == builtinUnit -> bindBuiltinUnit v
        //      | s == builtinBool -> bindBuiltinBool v   -- = bindBuiltinName
        //      | s == builtinNat  -> bindBuiltinNat  v   -- = bindBuiltinData
        //      | s == builtinList -> bindBuiltinData s v
        //      | otherwise        -> bindBuiltinName s v
        // ```
        //
        // The `bindAndSetHaskellCode`/`addHaskellPragma` half of
        // `bindBuiltinBool`/`bindBuiltinNat` is compilation only.
        BuiltinDescriptor::Data(mk, cs) => {
            let t = mk(tc)?;
            let v = term::check_expr(tc, e, t)?;
            if b != BuiltinId::BuiltinUnit {
                inductive_check(tc, b, cs.len(), v)?;
            }
            match b {
                BuiltinId::BuiltinUnit => bind_builtin_unit(tc, v),
                // `| s == builtinSigma -> bindBuiltinSigma v`.
                BuiltinId::BuiltinSigma => bind_builtin_sigma(tc, v),
                // `bindBuiltinData`: the only datatypes whose constructors are
                // bound *by the type's own pragma*, ordered by arity.
                // `| s == builtinList -> bindBuiltinData s v`
                // `| s == builtinMaybe -> bindBuiltinData s v`
                BuiltinId::BuiltinNat | BuiltinId::BuiltinList | BuiltinId::BuiltinMaybe => {
                    bind_builtin_data(tc, b, cs, v, agda_syntax::position::HasRange::range(e))
                }
                _ => bind_builtin_name(tc, b, v),
            }
        }

        // ```haskell
        // BuiltinDataCons t -> do
        //   v0 <- checkExpr e =<< t
        //   case e of A.Con{} -> return (); _ -> typeError $ BuiltinMustBeConstructor s e
        //   let v@(Con h _ []) = name v0
        //   bindBuiltinName s v
        //   when (s `elem` [builtinFalse, builtinTrue]) checkBuiltinBool
        // ```
        BuiltinDescriptor::DataCons(mk) => {
            let t = mk(tc)?;
            let v0 = term::check_expr(tc, e, t)?;
            if !matches!(term::scoped_expr(e), a::Expr::Con(_)) {
                return Err(builtin_must_be(
                    "BuiltinMustBeConstructor",
                    b,
                    "a constructor",
                ));
            }
            let v = con_head_of(tc, v0).ok_or_else(|| {
                builtin_must_be("BuiltinMustBeConstructor", b, "a constructor")
            })?;
            bind_builtin_name(tc, b, v)?;
            if matches!(b, BuiltinId::BuiltinTrue | BuiltinId::BuiltinFalse) {
                check_builtin_bool(tc)?;
            }
            Ok(())
        }
    }
}

/// `name (Lam h b) = name (absBody b); name (Con c ci _) = Con c ci []`.
///
/// The builtin table stores the *bare* constructor, so the implicit lambdas
/// `check_expr` inserted for a polymorphic constructor (`[] : {A : Set} → List A`
/// elaborates to `λ {A} → []`) are peeled back off.
fn con_head_of(tc: &mut Tc<'_>, mut v: crate::syntax_internal::TermId) -> Option<crate::syntax_internal::TermId> {
    loop {
        match tc.st.terms.view(v) {
            crate::syntax_internal::Term::Lam(_, b) => v = b.body,
            crate::syntax_internal::Term::Con(c, ci, _) => {
                return Some(tc.st.terms.con(Tier::Scratch, c, ci, &[]))
            }
            _ => return None,
        }
    }
}

/// `checkBuiltinBool`: "Check that we're not trying to bind true and false to
/// the same constructor."
fn check_builtin_bool(tc: &mut Tc<'_>) -> TCM<()> {
    let t = get_builtin(tc, BuiltinId::BuiltinTrue);
    let f = get_builtin(tc, BuiltinId::BuiltinFalse);
    if t.is_some() && t == f {
        return Err(type_error(
            "InvalidBuiltin",
            "Cannot bind TRUE and FALSE to the same constructor".to_owned(),
        ));
    }
    Ok(())
}

/// `inductiveCheck b n t`: "Checks that builtin with name `b` of type `t` is a
/// data type or inductive record with `n` constructors."
fn inductive_check(
    tc: &mut Tc<'_>,
    b: BuiltinId,
    n: usize,
    t: crate::syntax_internal::TermId,
) -> TCM<QNameId> {
    let no = || {
        type_error(
            "BuiltinMustBeData",
            format!(
                "The argument to BUILTIN {} must be a datatype with {n} constructors",
                b.get_builtin_id()
            ),
        )
    };
    let q = head_symbol(tc, t)?.ok_or_else(no)?;
    let d = tc.st.def_id(q).ok_or_else(no)?;
    let ok = match crate::opacity::visible_def(tc.st, &tc.env, d).as_deref().map(|def| &def.the_def) {
        Some(Defn::Datatype(dt)) => dt.cons.len() == n,
        // `Record { recInduction = ind } | n == 1 && ind /= Just CoInductive`.
        Some(Defn::Record(r)) => {
            n == 1 && r.induction != Some(agda_syntax::common::Induction::CoInductive)
        }
        _ => false,
    };
    if ok {
        Ok(q)
    } else {
        Err(no())
    }
}

/// `headSymbol`: reduce, then take the head `Def`, descending under `Lam`.
///
/// Upstream applies the `Lam` to a `__DUMMY_TERM__`; here the body is
/// inspected directly, which finds the same head because `List`'s binding term
/// is `Def List []` under however many lambdas `check_expr` inserted, never a
/// redex that the dummy would have to fire.
fn head_symbol(
    tc: &mut Tc<'_>,
    t: crate::syntax_internal::TermId,
) -> TCM<Option<QNameId>> {
    let mut t = crate::reduce::reduce(tc, t)?;
    loop {
        match tc.st.terms.view(t) {
            crate::syntax_internal::Term::Def(q, _) => return Ok(Some(q)),
            crate::syntax_internal::Term::Lam(_, b) => {
                t = crate::reduce::reduce(tc, b.body)?;
            }
            _ => return Ok(None),
        }
    }
}

/// `bindBuiltinData`: "Only use for datatypes with distinct arities of
/// constructors.  Binds the constructors together with the datatype."
///
/// Both lists are sorted by arity and zipped, which is why the doc comment
/// insists the arities are distinct: the sort is what pairs `zero` with `ZERO`
/// and `suc` with `SUC` without relying on declaration order.
fn bind_builtin_data(
    tc: &mut Tc<'_>,
    b: BuiltinId,
    bcs: &'static [BuiltinId],
    v: crate::syntax_internal::TermId,
    // `getRange name`: the range of the data type's name as the pragma's
    // checked expression `v` carries it, i.e. the pragma's expression.
    name_range: agda_syntax::position::Range,
) -> TCM<()> {
    bind_builtin_name(tc, b, v)?;
    let name = head_symbol(tc, v)?.ok_or_else(|| {
        type_error(
            "InvalidBuiltin",
            format!("BUILTIN {} is not a datatype", b.get_builtin_id()),
        )
    })?;
    let d = tc.st.def_id(name).ok_or_else(|| {
        type_error(
            "InvalidBuiltin",
            format!("BUILTIN {} is not a datatype", b.get_builtin_id()),
        )
    })?;
    let Some(Defn::Datatype(dt)) = crate::opacity::visible_def(tc.st, &tc.env, d).map(|def| def.the_def.clone()) else {
        return Err(type_error(
            "InvalidBuiltin",
            format!("BUILTIN {} is not a datatype", b.get_builtin_id()),
        ));
    };
    // `cs <- sortOnM getArity cs`, `getArity c = conArity <$> theDef`.
    let mut cs: Vec<(u32, QNameId)> = Vec::with_capacity(dt.cons.len());
    for c in dt.cons.iter().copied() {
        let arity = tc
            .st
            .def_id(c)
            .and_then(|i| tc.st.definition(i))
            .and_then(|def| match &def.the_def {
                Defn::Constructor(cd) => Some(cd.arity),
                _ => None,
            })
            .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())?;
        cs.push((arity, c));
    }
    cs.sort_by_key(|(a, _)| *a);
    // `bcis <- sortOnM (getBuiltinArity . builtinDesc) bcis`, where
    // `getBuiltinArity (BuiltinDataCons t) = arity <$> t` counts the `Pi`s.
    let mut bcis: Vec<(u32, BuiltinId, TypeOf)> = Vec::with_capacity(bcs.len());
    for bc in bcs.iter().copied() {
        let Some(BuiltinDescriptor::DataCons(mk)) = find_builtin_info(bc) else {
            return crate::monad::base::impossible();
        };
        let t = mk(tc)?;
        bcis.push((type_arity(tc, &t), bc, mk));
    }
    bcis.sort_by_key(|(a, _, _)| *a);
    if cs.len() != bcis.len() {
        return crate::monad::base::impossible();
    }
    // `zipWithM_ (\ c bci -> bindBuiltinInfo bci
    //   (A.Con $ unambiguous $ setRange (getRange name) c)) cs bcis`.
    for ((_, c), (_, bc, mk)) in cs.into_iter().zip(bcis) {
        let qn = agda_syntax::position::SetRange::set_range(tc.st.terms.qname(c).clone(), name_range.clone());
        let e = a::Expr::Con(Box::new(a::name::AmbiguousQName::unambiguous(qn)));
        bind_builtin_info(tc, bc, BuiltinDescriptor::DataCons(mk), &e)?;
    }
    Ok(())
}

/// `Agda.Syntax.Internal.arity`: how many `Pi`s a type has.
fn type_arity(tc: &Tc<'_>, t: &Type) -> u32 {
    let mut n = 0;
    let mut term = t.term;
    while let crate::syntax_internal::Term::Pi(_, cod) = tc.st.terms.term(term) {
        n += 1;
        term = cod.body.term;
    }
    n
}

/// `bindBuiltinUnit`.
fn bind_builtin_unit(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    let err = || {
        type_error(
            "InvalidBuiltin",
            "Builtin UNIT must be a singleton record type".to_owned(),
        )
    };
    let q = head_symbol(tc, v)?.ok_or_else(err)?;
    let d = tc.st.def_id(q).ok_or_else(err)?;
    let con = match crate::opacity::visible_def(tc.st, &tc.env, d).as_deref().map(|def| &def.the_def) {
        Some(Defn::Record(r)) if r.fields.is_empty() => r.con_head,
        _ => return Err(err()),
    };
    bind_builtin_name(tc, BuiltinId::BuiltinUnit, v)?;
    let unit = tc
        .st
        .terms
        .con(Tier::Scratch, con, agda_syntax::common::ConOrigin::ConOSystem, &[]);
    bind_builtin_name(tc, BuiltinId::BuiltinUnitUnit, unit)
}

/// `bindBuiltinSigma`.
///
/// ```haskell
/// bindBuiltinSigma t = do
///   def <- getConstInfo =<< fromMaybe __IMPOSSIBLE__ <$> getDef t
///   case theDef def of
///     Record { recFields = [_fst, _snd], recTel = tel } ->
///       case map (snd . unDom) $ telToList tel of
///         -- [@0:Level, @1:Level, @2:Set@0, @3:(_:@0)->Set@2, @4:@1, @5:(@1 @0)]
///         [_lA, _lB, _sA, _sB, El _ (Var 1 []), El _ (Var 1 [Apply (Arg _ (Var 0 []))])] ->
///           bindBuiltinName builtinSigma t
///         tel' -> typeError $ InvalidBuiltin "Builtin SIGMA: wrong field types"
///     _ -> typeError $ InvalidBuiltin "Builtin SIGMA must be a record type with two fields"
/// ```
///
/// # This hook is the whole soundness content of `BUILTIN SIGMA`
///
/// `find_builtin_info`'s type constrains the *parameters* and `inductive_check`
/// constrains "record, one constructor, not coinductive".  Neither looks at the
/// fields, and `getSigmaKit`'s consumers — `Quote.hs`, `Unquote.hs`,
/// `Primitive.hs`'s `ToTerm (a, b)`, `Glue.hs` — all read `recFields = [fst,
/// snd]` **positionally**.  So
///
/// ```agda
/// record Σ′ {a b} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
///   field snd : ?   -- swapped
///         fst : ?
/// ```
///
/// is *not* caught by anything else in the pipeline when both fields happen to
/// have the same type, which is why the last two telescope entries are matched
/// by de Bruijn index rather than by name.  `@4 : @1` says "the first field's
/// type is the third parameter `A`", and `@5 : @1 @0` says "the second field's
/// type is the fourth parameter `B` applied to the first field".  Swap the
/// fields and the second entry becomes `@2 @0`, which this rejects.
///
/// # Deviation: `getDef` is [`head_symbol`]
///
/// Upstream's `getDef` reduces and takes the `Def` head, `__IMPOSSIBLE__`ing on
/// anything else.  [`head_symbol`] is that, also descending under `Lam`, and is
/// what [`bind_builtin_unit`] already uses for the identical purpose.  Where
/// upstream has `__IMPOSSIBLE__` this returns the record-shape error instead:
/// "unreachable" is a claim about `check_expr`, and an error is the honest
/// direction for a claim this function cannot verify.
fn bind_builtin_sigma(tc: &mut Tc<'_>, v: crate::syntax_internal::TermId) -> TCM<()> {
    use crate::syntax_internal::{Elim, Term};

    let not_a_record = || {
        type_error(
            "InvalidBuiltin",
            "Builtin SIGMA must be a record type with two fields".to_owned(),
        )
    };
    let wrong_fields = || {
        type_error(
            "InvalidBuiltin",
            "Builtin SIGMA: wrong field types".to_owned(),
        )
    };

    let q = head_symbol(tc, v)?.ok_or_else(not_a_record)?;
    let d = tc.st.def_id(q).ok_or_else(not_a_record)?;
    // `Record { recFields = [_fst, _snd], recTel = tel }`.
    let tel = match crate::opacity::visible_def(tc.st, &tc.env, d).as_deref().map(|def| &def.the_def) {
        Some(Defn::Record(r)) if r.fields.len() == 2 => r.tel.clone(),
        _ => return Err(not_a_record()),
    };

    // The list pattern has exactly six elements: four parameters and two
    // fields.  `recTel` here is `Γ ++ parameters ++ fields` (see
    // `rules::record`), so a `Σ` declared inside a parameterised module has a
    // longer telescope and lands in upstream's `tel'` arm too.
    if tel.entries.len() != 6 {
        return Err(wrong_fields());
    }
    // `El _ (Var 1 [])` — the first field's type is the parameter `A`.
    let fst_ty = tc.st.terms.dom(tel.entries[4].dom).value;
    match tc.st.terms.view(fst_ty) {
        Term::Var(1, es) if es.is_empty() => {}
        _ => return Err(wrong_fields()),
    }
    // `El _ (Var 1 [Apply (Arg _ (Var 0 []))])` — the second field's type is
    // the parameter `B` applied to the first field.
    let snd_ty = tc.st.terms.dom(tel.entries[5].dom).value;
    let ok = match tc.st.terms.view(snd_ty) {
        Term::Var(1, es) if es.len() == 1 => match tc.st.terms.spine(snd_ty)[0] {
            Elim::Apply(_, a) => matches!(tc.st.terms.view(a), Term::Var(0, e) if e.is_empty()),
            _ => false,
        },
        _ => false,
    };
    if !ok {
        return Err(wrong_fields());
    }
    bind_builtin_name(tc, BuiltinId::BuiltinSigma, v)
}

/// The `QName` of `e` when `e` is `A.Def q` — upstream's `case e of A.Def q`.
pub(crate) fn def_head(tc: &mut Tc<'_>, e: &a::Expr) -> Option<QNameId> {
    match term::scoped_expr(e) {
        a::Expr::Def_(d) if matches!(d.suffix, a::Suffix::NoSuffix) => {
            Some(tc.st.terms.intern_qname(d.name.clone()))
        }
        _ => None,
    }
}

/* -------------------------------------------------------------------------- */
/* bindBuiltinNoDef                                                           */
/* -------------------------------------------------------------------------- */

/// `bindBuiltinNoDef b q`: a `{-# BUILTIN b q #-}` that *declares* `q`.
///
/// Upstream's comment: "Since their type is closed, it does not matter whether
/// we are in a parameterized module when we declare them.  We simply ignore
/// the parameters."  Hence `bindBuiltinNoDef b q = inTopContext $ do …`
/// (`Rules/Builtin.hs:945`).
pub fn bind_builtin_no_def(tc: &mut Tc<'_>, b: BuiltinId, q: &a::name::QName) -> TCM<()> {
    tc.in_top_context(|tc| bind_builtin_no_def_(tc, b, q))
}

fn bind_builtin_no_def_(tc: &mut Tc<'_>, b: BuiltinId, q: &a::name::QName) -> TCM<()> {
    // `when (b `elem` sizeBuiltins) $ requireOptionSizedTypes $
    //   "to declare size BUILTIN " ++! getBuiltinId b`.
    if crate::sized_types::is_size_builtin(b) {
        crate::sized_types::require_option_sized_types(
            tc,
            &format!("to declare size BUILTIN {}", b.get_builtin_id()),
        )?;
    }
    let Some(desc) = find_builtin_info(b) else {
        return Err(TCErr::NotImplemented(
            "this BUILTIN (Rules/Builtin.hs coreBuiltins has no entry ported for it)",
        ));
    };
    match desc {
        // ```haskell
        // Just (BuiltinSort builtinSort) -> do
        //   let s = …; def = PrimitiveSort builtinSort s
        //   case builtinSort of SortIntervalUniv -> requireCubical CWithoutGlue; _ -> return ()
        //   addConstant' q defaultArgInfo (sort $ univSort s) def
        //   bindBuiltinName b $ Def q []
        // ```
        BuiltinDescriptor::Sort(bs) => {
            // `case builtinSort of SortIntervalUniv -> requireCubical CWithoutGlue`.
            if matches!(bs, BuiltinSort::SortIntervalUniv) {
                require_cubical(tc, common::Cubical::CWithoutGlue)?;
            }
            let s = bs.sort(tc, Tier::Scratch);
            // `sort $ univSort s`: the name of the sort `s` *inhabits*
            // `univSort s`, so its type is that sort as a type
            // (`IUniv : SSet₁`, `LevelUniv : Set₁`).  This used to be `sort
            // s`, which typed `IUniv : IUniv`: `bad : IUniv; bad = IUniv`
            // was accepted (a wrong accept), and `IUniv' : SSet₁; IUniv' =
            // IUniv` (`Succeed/CubicalPrims`) was rejected.
            let us = crate::conversion::sorts::univ_sort_of(tc, Tier::Scratch, s)
                .unwrap_or_else(|_| tc.st.terms.univ_sort_of(Tier::Scratch, s));
            let ty = sort_as_type(tc, us);
            // `PrimitiveSort builtinSort s`.  This port's `Defn::Primitive`
            // covers both of upstream's `PrimitiveDefn` and
            // `PrimitiveSortDefn` (see `monad/state.rs`); the *sort* is
            // carried as the definition's compiled body, which is what makes
            // `Def q []` reduce to `Sort s` — exactly the reduction
            // `PrimitiveSort` exists to provide, and exactly the trick
            // upstream itself uses for `SizeUniv` in this same function.
            let body = tc.st.terms.sort_term(Tier::Scratch, s);
            let body = tc.st.terms.promote(body).get();
            let cc = tc.st.add_cc(crate::compiled_clause::CompiledClauses::done(
                0,
                crate::syntax_internal::ClauseRecursive::NotRecursive,
                Box::new([]),
                body,
            ));
            add_constant_closed(
                tc,
                q,
                ty,
                Defn::Primitive(Box::new(PrimitiveData {
                    abstr: IsAbstract::ConcreteDef,
                    name: agda_utils::intern(b.get_builtin_id()),
                    clauses: Box::new([]),
                    inv: Default::default(),
                    compiled: Some(cc),
                    opaque: IsOpaque::TransparentDef,
                    // No clauses, so no coverage obligation to have
                    // discharged; the tree above is built here, not compiled
                    // from a user's clause list.
                    covered: false,
                    // Likewise no clauses, so no termination obligation: the
                    // tree above is built here and is not a user recursion.
                    terminates: false,
                })),
            )?;
            let qid = tc.st.terms.intern_qname(q.clone());
            let v = tc.st.terms.def(Tier::Scratch, qid, &[]);
            bind_builtin_name(tc, b, v)
        }
        // ```haskell
        // Just (BuiltinPostulate rel mt) -> do
        //   t <- mt
        //   addConstant' q (setRelevance rel defaultArgInfo) t defaultAxiom
        //   builtinSizeHook b q t
        //   bindBuiltinName b $ Def q []
        // ```
        //
        // Upstream's `def fun` has a `b == builtinSizeUniv` arm that installs a
        // clause body; sized types are cancelled here (`DialectPolicy`) and
        // `SIZEUNIV` is not in this table, so the arm is `defaultAxiom` always.
        // `builtinSizeHook` is likewise sized-types-only.
        BuiltinDescriptor::Postulate(rel, mk) => {
            let t = mk(tc)?;
            // `setRelevance rel defaultArgInfo`.  Every builtin this arm can
            // reach is `relevant`, and `add_constant_closed` writes the default
            // modality; a non-default one would need a `Definition::modality`
            // patch that does not exist, so it is refused rather than dropped.
            if rel != common::relevant() {
                return Err(TCErr::NotImplemented(
                    "BUILTIN with no definition at a non-default relevance \
                     (Rules/Builtin.hs bindBuiltinNoDef.s setRelevance)",
                ));
            }
            if b == BuiltinId::BuiltinSizeUniv {
                // `def fun | b == builtinSizeUniv = FunctionDefn $ fun
                //   { _funClauses = [ … clauseBody = Just $ Sort sSizeUniv ]
                //   , _funCompiled = Just (CC.Done 0 NotRecursive [] $ Sort sSizeUniv)
                //   , _funTerminates = Just True }`: `SizeUniv` reduces to
                // the sort.  Carried as the `Sort` arm above carries a builtin
                // sort, a definition whose compiled body is the sort.
                let s = tc
                    .st
                    .terms
                    .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::SizeUniv);
                let body = tc.st.terms.sort_term(Tier::Scratch, s);
                let body = tc.st.terms.promote(body).get();
                let cc = tc.st.add_cc(crate::compiled_clause::CompiledClauses::done(
                    0,
                    crate::syntax_internal::ClauseRecursive::NotRecursive,
                    Box::new([]),
                    body,
                ));
                add_constant_closed(
                    tc,
                    q,
                    t,
                    Defn::Primitive(Box::new(PrimitiveData {
                        abstr: IsAbstract::ConcreteDef,
                        name: agda_utils::intern(b.get_builtin_id()),
                        clauses: Box::new([]),
                        inv: Default::default(),
                        compiled: Some(cc),
                        opaque: IsOpaque::TransparentDef,
                        covered: false,
                        terminates: false,
                    })),
                )?;
            } else {
                add_constant_closed(
                    tc,
                    q,
                    t,
                    Defn::Axiom {
                        constr_transp: false,
                    },
                )?;
            }
            let qid = tc.st.terms.intern_qname(q.clone());
            // `builtinSizeHook b q t`.
            crate::sized_types::builtin_size_hook(tc, b, qid);
            let v = tc.st.terms.def(Tier::Scratch, qid, &[]);
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // Just (BuiltinPrim name axioms) -> do
        //   PrimImpl t pf <- lookupPrimitiveFunction name
        //   bindPrimitive name $ pf { primFunName = q }
        //   let v = Def q []
        //       def = Primitive { …, primCompiled = Just (CC.Done 0 NotRecursive [] $ Def q []) }
        //   addConstant q $ (defaultDefn defaultArgInfo q t lang def)
        //     { defArgOccurrences = primFunArgOccurrences pf }
        //   axioms v
        //   bindBuiltinName b v
        // ```
        //
        // The `primCompiled = Just (Done 0 … (Def q []))` is upstream's own
        // fixed point: the case tree for `Partial` reduces `Partial` to itself,
        // so that the *primitive dispatch* (not the case tree) is what unfolds
        // it.  Reproducing it keeps `reduce.rs`'s `unfold_def` from reporting
        // `MissingClauses` for a definition that is not missing anything.
        BuiltinDescriptor::Prim(p, mk, axioms) => {
            let t = mk(tc)?;
            let impl_ = crate::primitive::lookup_possibly_trusted_primitive_function(tc, p)?;
            let qid = tc.st.terms.intern_qname(q.clone());
            bind_primitive(
                tc,
                p,
                PrimFun {
                    name: qid,
                    arity: impl_.arity,
                    arg_occurrences: impl_.arg_occurrences.clone(),
                },
            )?;
            let body = tc.st.terms.def(Tier::Persistent, qid, &[]);
            let cc = tc.st.add_cc(crate::compiled_clause::CompiledClauses::done(
                0,
                crate::syntax_internal::ClauseRecursive::NotRecursive,
                Box::new([]),
                body,
            ));
            add_constant_closed(
                tc,
                q,
                t,
                Defn::Primitive(Box::new(PrimitiveData {
                    abstr: IsAbstract::ConcreteDef,
                    name: agda_utils::intern(p.as_str()),
                    clauses: Box::new([]),
                    inv: Default::default(),
                    compiled: Some(cc),
                    opaque: IsOpaque::TransparentDef,
                    // No clauses, so no coverage obligation to have
                    // discharged; the tree above is built here, not compiled
                    // from a user's clause list.
                    covered: false,
                    // Likewise no clauses, so no termination obligation: the
                    // tree above is built here and is not a user recursion.
                    terminates: false,
                })),
            )?;
            let Some(d) = tc.st.def_id(qid) else {
                return crate::monad::base::impossible();
            };
            tc.st.patch_defn(
                d,
                DefnPatch::DefArgOccurrences(impl_.arg_occurrences),
            );
            let v = tc.st.terms.def(Tier::Scratch, qid, &[]);
            axioms(tc, v)?;
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // Just (BuiltinData mt cs) -> do
        //   t <- mt
        //   addConstant' q defaultArgInfo t (Datatype { dataPars = 0, dataIxs = 0,
        //     dataCons = [], dataSort = getSort t, … })
        //   bindBuiltinName b $ Def q []
        // ```
        BuiltinDescriptor::Data(mk, _cs) => {
            let t = mk(tc)?;
            // `dataSort = getSort t`.
            let sort_as_ty = sort_as_type(tc, t.sort);
            let sort = tc.st.terms.promote_ty(sort_as_ty);
            add_constant_closed(
                tc,
                q,
                t,
                Defn::Datatype(Box::new(crate::monad::state::DatatypeData {
// Set to `true` by `check_positivity` only when the policy says
                    // the check ran; see `DatatypeData::positivity_checked`.
                    positivity_checked: false,
                    universe_check_off: false,
                    n_pars: 0,
                    n_ixs: 0,
                    clause: None,
                    cons: Box::new([]),
                    sort,
                    // Upstream writes `dataMutual = Nothing` here *and*
                    // `dataPositivityCheck = NoPositivityCheck`, and its
                    // positivity checker reads the second: `I` is never put in
                    // an occurrence graph.  This port has no
                    // `dataPositivityCheck` field, and its post-pass audit
                    // reads `dataMutual = Nothing` as "positivity never ran",
                    // which for a pragma-declared type with no constructors is
                    // not a gap but the intended state.  `Some([])` is the
                    // same claim upstream's `NoPositivityCheck` makes: nothing
                    // to check, nothing mutual with it.
                    mutual: Some(Box::new([])),
                    abstr: IsAbstract::ConcreteDef,
                    path_cons: Box::new([]),
                    transp: None,
                    transp_ix: None,
                })),
            )?;
            let qid = tc.st.terms.intern_qname(q.clone());
            let v = tc.st.terms.def(Tier::Scratch, qid, &[]);
            bind_builtin_name(tc, b, v)
        }

        // ```haskell
        // Just (BuiltinDataCons mt) -> do
        //   t <- mt
        //   d <- return $! getPrimName $ unEl t
        //   let ch = ConHead q IsData Inductive []
        //   addConstant' q defaultArgInfo t (Constructor { conPars = 0, conArity = 0, … })
        //   addDataCons d [q]
        //   bindBuiltinName b $ Con ch ConOSystem []
        // ```
        //
        // Upstream's own comment on the zeros is "Andrea TODO: fix zeros"; the
        // only builtins that reach this arm are `i0` and `i1`, which genuinely
        // have no parameters and no arguments.
        BuiltinDescriptor::DataCons(mk) => {
            let t = mk(tc)?;
            let Some(d) = crate::monad::builtin::get_prim_name(&tc.st.terms, t.term) else {
                return Err(builtin_must_be(
                    "BuiltinMustBeConstructor",
                    b,
                    "a constructor of a data type",
                ));
            };
            let qid = tc.st.terms.intern_qname(q.clone());
            let ch = tc.st.terms.intern_con_head(crate::syntax_internal::ConHead {
                name: qid,
                data_record: agda_syntax::common::DataOrRecord::IsData,
                inductive: common::Induction::Inductive,
                fields: Box::new([]),
            });
            add_constant_closed(
                tc,
                q,
                t,
                Defn::Constructor(Box::new(crate::monad::state::ConstructorData {
inline: false,
                    n_pars: 0,
                    arity: 0,
                    src_con: ch,
                    data_name: d,
                    abstr: IsAbstract::ConcreteDef,
                    inductive: common::Induction::Inductive,
                    comp: None,
                    proj: None,
                    forced: Box::new([]),
                    erased: None,
                    erasure: false,
                })),
            )?;
            // `addDataCons d [q]`.
            let Some(dd) = tc.st.def_id(d) else {
                return crate::monad::base::impossible();
            };
            let mut cons: Vec<QNameId> = match tc.st.definition(dd).map(|def| &def.the_def) {
                Some(Defn::Datatype(data)) => data.cons.to_vec(),
                _ => {
                    return Err(builtin_must_be(
                        "BuiltinMustBeConstructor",
                        b,
                        "a constructor of a data type",
                    ))
                }
            };
            if !cons.contains(&qid) {
                cons.push(qid);
            }
            tc.st
                .patch_defn(dd, DefnPatch::DataCons(cons.into_boxed_slice()));
            let v = tc
                .st
                .terms
                .con(Tier::Scratch, ch, common::ConOrigin::ConOSystem, &[]);
            bind_builtin_name(tc, b, v)
        }

        // `Just{} -> __IMPOSSIBLE__`: upstream's catch-all, and
        // `BuiltinUnknown` is the only descriptor it can still catch.
        //
        // It is genuinely unreachable rather than merely believed to be: this
        // path is `BuiltinNoDefPragma`, which the scope checker emits only for
        // a `{-# BUILTIN b X #-}` whose `X` has no definition of its own, and
        // `builtin_kind_of_name` answers `OtherDefName` for an `Unknown` — the
        // one kind that is *not* in `builtinsNoDef`.  An error rather than a
        // panic, because "unreachable" is a claim about another crate.
        BuiltinDescriptor::Unknown(_) | BuiltinDescriptor::UnknownVerified(..) => Err(type_error(
            "InvalidBuiltin",
            format!(
                "BUILTIN {} needs a name that is already defined",
                b.get_builtin_id()
            ),
        )),
    }
}

/// `addConstant' q defaultArgInfo t def`, in the empty context.
///
/// Upstream's `addConstant` quantifies the definition over the context
/// telescope; `bindBuiltinNoDef` runs `inTopContext`, so there is nothing to
/// quantify over and the `abstract` is the identity.  The precondition is
/// asserted rather than assumed: a non-empty context here would store a type
/// with a dangling de Bruijn index, which is the wrong-accept
/// `Rules/Decl.hs`'s `add_constant` exists to prevent.
fn add_constant_closed(
    tc: &mut Tc<'_>,
    q: &a::name::QName,
    ty: Type,
    the_def: Defn,
) -> TCM<()> {
    if tc.env.context.len() != 0 {
        return Err(TCErr::NotImplemented(
            "BUILTIN pragma under binders (Rules/Builtin.hs bindBuiltinNoDef's \
             inTopContext)",
        ));
    }
    let qid = tc.st.terms.intern_qname(q.clone());
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    let ty = tc.st.terms.promote_ty(ty);
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        modality: common::default_modality(),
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
        the_def,
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_six_universes_and_leveluniv_are_the_ported_sorts() {
        use BuiltinId as B;
        for b in [
            B::BuiltinProp,
            B::BuiltinSet,
            B::BuiltinStrictSet,
            B::BuiltinPropOmega,
            B::BuiltinSetOmega,
            B::BuiltinSSetOmega,
            B::BuiltinLevelUniv,
        ] {
            assert!(
                matches!(find_builtin_info(b), Some(BuiltinDescriptor::Sort(_))),
                "{b:?} should be a BuiltinSort"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::PrimName));
        }
    }

    /// The seven `builtinPostulate` rows, transcribed from `coreBuiltins`
    /// lines 104-113.  The *kind* matters as much as the presence: a
    /// `BuiltinPostulate` is `AxiomName`, and `builtinKindOfName` is what the
    /// scope checker consults, so a row typed as `Data` by mistake would bind
    /// the name at the wrong `KindOfName` and never be noticed by the type
    /// check that follows.
    #[test]
    fn the_seven_opaque_base_types_are_postulates() {
        use BuiltinId as B;
        for b in [
            B::BuiltinWord64,
            B::BuiltinFloat,
            B::BuiltinChar,
            B::BuiltinString,
            B::BuiltinQName,
            B::BuiltinAgdaMeta,
            B::BuiltinIO,
        ] {
            assert!(
                matches!(
                    find_builtin_info(b),
                    Some(BuiltinDescriptor::Postulate(Relevance::Relevant(_), _))
                ),
                "{b:?} should be a BuiltinPostulate"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::AxiomName));
        }
    }

    /// `MAYBE` is a `BuiltinData` with exactly the two constructors upstream
    /// lists, in upstream's order.  The *list* is what `bindBuiltinData` pairs
    /// against the datatype's own constructors by arity, so a row naming them
    /// in the wrong set is a mis-binding this test catches and a type check
    /// cannot.
    #[test]
    fn maybe_is_data_with_nothing_and_just() {
        use BuiltinId as B;
        match find_builtin_info(B::BuiltinMaybe) {
            Some(BuiltinDescriptor::Data(_, cs)) => {
                assert_eq!(cs, &[B::BuiltinNothing, B::BuiltinJust]);
            }
            _ => panic!("MAYBE should be a BuiltinData"),
        }
        assert_eq!(builtin_kind_of_name(B::BuiltinMaybe), Some(KindOfName::DataName));
        for c in [B::BuiltinNothing, B::BuiltinJust] {
            assert!(matches!(
                find_builtin_info(c),
                Some(BuiltinDescriptor::DataCons(_))
            ));
            assert_eq!(builtin_kind_of_name(c), Some(KindOfName::ConName));
        }
    }

    /// The table is *partial on purpose*: an entry that is not transcribed
    /// must stay `None` so that `bind_builtin` refuses rather than binding
    /// something it has not checked.  These are the ones this wave left out
    /// and the next wave should pick up, so the test is also the list.
    ///
    /// `SIGMA`, `INTEGER`, `INTEGERPOS` and `INTEGERNEGSUC` used to be here.
    /// They are live now and have moved to [`the_sigma_row_is_bound`] and
    /// [`the_integer_triple_is_bound`], which are the tests that would notice
    /// them being silently dropped again.
    ///
    /// `SIGMACON` is **not** in either list and stays `None` on purpose:
    /// upstream's `coreBuiltins` has no row for it either — it appears only as
    /// the one-element constructor list of the `SIGMA` row, whose length is all
    /// `inductiveCheck` wants — so a `{-# BUILTIN SIGMACON _,_ #-}` is refused
    /// by both implementations.  It is asserted below rather than here because
    /// it is not waiting on anyone.
    /// The reflection rows used to be listed here as withheld; they are
    /// transcribed now (`rules::builtin_reflection`) and bound by the
    /// ordinary `Data`/`DataCons`/`Postulate` arms, which run upstream's
    /// checks.  `scripts/reflection-oracle.sh` is their differential test.
    #[test]
    fn the_reflection_rows_are_bound_with_their_upstream_kind() {
        use BuiltinId as B;
        assert!(matches!(find_builtin_info(B::BuiltinArg), Some(BuiltinDescriptor::Data(_, cs)) if cs == [B::BuiltinArgArg]));
        assert!(matches!(find_builtin_info(B::BuiltinAgdaLiteral), Some(BuiltinDescriptor::Data(_, cs)) if cs.len() == 7));
        assert!(matches!(find_builtin_info(B::BuiltinAgdaPattern), Some(BuiltinDescriptor::Data(_, cs)) if cs.len() == 6));
        assert!(matches!(find_builtin_info(B::BuiltinAgdaTermVar), Some(BuiltinDescriptor::DataCons(_))));
        assert!(matches!(find_builtin_info(B::BuiltinAgdaTCMBind), Some(BuiltinDescriptor::Postulate(..))));
        assert!(find_builtin_info(B::BuiltinSigmaCon).is_none());
    }

    #[test]
    fn the_level_family_is_a_postulate_and_three_primitives() {
        assert!(matches!(
            find_builtin_info(BuiltinId::BuiltinLevel),
            Some(BuiltinDescriptor::Postulate(Relevance::Relevant(_), _))
        ));
        assert_eq!(
            builtin_kind_of_name(BuiltinId::BuiltinLevel),
            Some(KindOfName::AxiomName)
        );
        for (b, p) in [
            (BuiltinId::BuiltinLevelZero, PrimitiveId::PrimLevelZero),
            (BuiltinId::BuiltinLevelSuc, PrimitiveId::PrimLevelSuc),
            (BuiltinId::BuiltinLevelMax, PrimitiveId::PrimLevelMax),
        ] {
            match find_builtin_info(b) {
                Some(BuiltinDescriptor::Prim(p2, _, _)) => assert_eq!(p2, p),
                _ => panic!("{b:?} should be a BuiltinPrim"),
            }
        }
    }

    /// The table refuses everything it has not ported, rather than binding it
    /// approximately.
    ///
    /// `REWRITE` and `SIZEUNIV` are the two most-used builtins in `~/agda/test`
    /// that this build does not bind at all, each for a stated reason:
    /// `addRewriteRules` and `requireOptionSizedTypes`.
    ///
    /// `INTERVAL` used to be here, standing for the third refusal reason,
    /// `requireCubical`.  That reason is gone —
    /// [`crate::primitive::cubical::base::require_cubical`] is ported and reads
    /// `PragmaOptions::cubical` — so the whole cubical block of `coreBuiltins`
    /// is live and `INTERVAL` has moved to [`the_interval_is_bound`].
    ///
    /// `LIST`/`NIL`/`CONS` used to be in this list, for the fourth reason — a
    /// measured elaborator gap.  That gap is closed and the three rows are
    /// live, so they have moved to [`the_list_triple_is_bound`], which is the
    /// test that would notice them being silently dropped again.
    ///
    /// `EQUALITY` and `REFL` are **not** in this list even though
    /// [`find_builtin_info`] answers `None` for them, because upstream has no
    /// `coreBuiltins` entry for them either: [`bind_builtin`] dispatches
    /// `EQUALITY` to [`bind_builtin_equality`] before the table is consulted,
    /// and `REFL` is bound from there.  [`the_equality_pair_is_bound_off_table`]
    /// is what pins that.
    #[test]
    fn an_unported_builtin_has_no_entry() {
        for b in [BuiltinId::BuiltinRewrite] {
            assert!(find_builtin_info(b).is_none(), "{b:?} must not be bound");
            assert_eq!(builtin_kind_of_name(b), None);
        }
    }

    /// The six size builtins are `builtinPostulate`s (`Rules/Builtin.hs:306`).
    #[test]
    fn the_size_builtins_are_postulates() {
        for b in [
            BuiltinId::BuiltinSizeUniv,
            BuiltinId::BuiltinSize,
            BuiltinId::BuiltinSizeLt,
            BuiltinId::BuiltinSizeSuc,
            BuiltinId::BuiltinSizeInf,
            BuiltinId::BuiltinSizeMax,
        ] {
            assert!(matches!(find_builtin_info(b), Some(BuiltinDescriptor::Postulate(..))), "{b:?}");
            assert!(crate::sized_types::is_size_builtin(b));
        }
    }

    /// The fourteen cubical rows of `coreBuiltins`, at the shapes upstream
    /// gives them.  `INTERVAL` is a `BuiltinData` with exactly `i0` and `i1`,
    /// and `PARTIAL`/`PARTIALP` are `BuiltinPrim`s pointing at the two
    /// primitives — getting either wrong would bind `Partial` to something
    /// that is not `IsOne φ → A`.
    #[test]
    fn the_interval_is_bound() {
        match find_builtin_info(BuiltinId::BuiltinInterval) {
            Some(BuiltinDescriptor::Data(_, cs)) => {
                assert_eq!(cs, &[BuiltinId::BuiltinIZero, BuiltinId::BuiltinIOne]);
            }
            _ => panic!("INTERVAL must be a BuiltinData"),
        }
        assert_eq!(
            builtin_kind_of_name(BuiltinId::BuiltinInterval),
            Some(KindOfName::DataName)
        );
        for b in [BuiltinId::BuiltinIZero, BuiltinId::BuiltinIOne] {
            assert!(matches!(
                find_builtin_info(b),
                Some(BuiltinDescriptor::DataCons(_))
            ));
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::ConName));
        }
        assert!(matches!(
            find_builtin_info(BuiltinId::BuiltinPartial),
            Some(BuiltinDescriptor::Prim(PrimitiveId::PrimPartial, ..))
        ));
        assert!(matches!(
            find_builtin_info(BuiltinId::BuiltinPartialP),
            Some(BuiltinDescriptor::Prim(PrimitiveId::PrimPartialP, ..))
        ));
        // The seven postulates, all `builtinPostulateC CWithoutGlue`.
        for b in [
            BuiltinId::BuiltinIsOne,
            BuiltinId::BuiltinItIsOne,
            BuiltinId::BuiltinIsOne1,
            BuiltinId::BuiltinIsOne2,
            BuiltinId::BuiltinIsOneEmpty,
            BuiltinId::BuiltinPathP,
            BuiltinId::BuiltinSub,
            BuiltinId::BuiltinSubIn,
        ] {
            assert!(
                matches!(find_builtin_info(b), Some(BuiltinDescriptor::Postulate(..))),
                "{b:?}"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::AxiomName));
        }
        assert!(matches!(
            find_builtin_info(BuiltinId::BuiltinIntervalUniv),
            Some(BuiltinDescriptor::Sort(BuiltinSort::SortIntervalUniv))
        ));
    }

    /// `LIST`, `NIL` and `CONS`, at the three shapes `coreBuiltins` gives them:
    ///
    /// ```haskell
    /// (builtinList |-> BuiltinData (tset --> tset) [builtinNil, builtinCons])
    /// (builtinNil  |-> BuiltinDataCons (hPi "A" tset (el (list v0))))
    /// (builtinCons |-> BuiltinDataCons (hPi "A" tset (tv0 --> el (list v0) --> el (list v0))))
    /// ```
    ///
    /// The row was written, measured and *withheld* for a whole session
    /// because `bindBuiltinData` could not check `_∷_` — an eta-contracted
    /// constructor — against its type.  Pin it, so that a future regression in
    /// `conversion`'s `absBody` handling shows up as this test rather than as
    /// one more `NotImplemented`.
    #[test]
    fn the_list_triple_is_bound() {
        match find_builtin_info(BuiltinId::BuiltinList) {
            Some(BuiltinDescriptor::Data(_, cs)) => {
                assert_eq!(cs, &[BuiltinId::BuiltinNil, BuiltinId::BuiltinCons]);
            }
            _ => panic!("LIST must be a BuiltinData"),
        }
        for b in [BuiltinId::BuiltinNil, BuiltinId::BuiltinCons] {
            assert!(
                matches!(find_builtin_info(b), Some(BuiltinDescriptor::DataCons(_))),
                "{b:?} must be a BuiltinDataCons"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::ConName));
        }
        assert_eq!(
            builtin_kind_of_name(BuiltinId::BuiltinList),
            Some(KindOfName::DataName)
        );
    }

    /// `SIGMA` is a `BuiltinData` whose constructor list is the single
    /// `SIGMACON` — and `SIGMACON` itself stays refused, exactly as upstream
    /// leaves it (`coreBuiltins` has no row for it; it is only ever the thing
    /// `inductiveCheck` counts).
    ///
    /// `builtin_kind_of_name SIGMA` must be `DataName`, which is upstream's
    /// "Andreas, 2020-04-13: Crude.  Could be @RecName@." arm — `Σ` is the one
    /// row in this table where that comment actually bites, and it bites the
    /// same way in both implementations.
    #[test]
    fn the_sigma_row_is_bound() {
        match find_builtin_info(BuiltinId::BuiltinSigma) {
            Some(BuiltinDescriptor::Data(_, cs)) => {
                assert_eq!(cs, &[BuiltinId::BuiltinSigmaCon]);
            }
            _ => panic!("SIGMA must be a BuiltinData"),
        }
        assert_eq!(
            builtin_kind_of_name(BuiltinId::BuiltinSigma),
            Some(KindOfName::DataName)
        );
        assert!(
            find_builtin_info(BuiltinId::BuiltinSigmaCon).is_none(),
            "SIGMACON has no coreBuiltins row upstream and must stay refused"
        );
    }

    /// `INTEGER` and its two constructors.  The constructors share a type, so
    /// this is *not* a `bindBuiltinData` row — asserting the descriptor shape
    /// is what stops someone routing it through the arity sort, which would
    /// pair the two names arbitrarily.
    #[test]
    fn the_integer_triple_is_bound() {
        match find_builtin_info(BuiltinId::BuiltinInteger) {
            Some(BuiltinDescriptor::Data(_, cs)) => {
                assert_eq!(
                    cs,
                    &[BuiltinId::BuiltinIntegerPos, BuiltinId::BuiltinIntegerNegSuc]
                );
            }
            _ => panic!("INTEGER must be a BuiltinData"),
        }
        assert_eq!(
            builtin_kind_of_name(BuiltinId::BuiltinInteger),
            Some(KindOfName::DataName)
        );
        for b in [
            BuiltinId::BuiltinIntegerPos,
            BuiltinId::BuiltinIntegerNegSuc,
        ] {
            assert!(
                matches!(find_builtin_info(b), Some(BuiltinDescriptor::DataCons(_))),
                "{b:?} must be a BuiltinDataCons"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::ConName));
        }
    }

    /// `EQUALITY` is bound, and deliberately not through the table: its type is
    /// whatever the user's `data _≡_` says, so `bindBuiltinEquality` checks the
    /// *shape* of the constructor instead.  If somebody ever adds a
    /// `coreBuiltins` row for it, `bind_builtin`'s early dispatch would shadow
    /// the row silently — this is the test that notices.
    #[test]
    fn the_equality_pair_is_bound_off_table() {
        assert!(find_builtin_info(BuiltinId::BuiltinEquality).is_none());
        assert!(find_builtin_info(BuiltinId::BuiltinRefl).is_none());
    }

    /// The `Agda.Builtin.Bool`/`Nat`/`Unit` entries, which are the ones that
    /// take those three modules' import cones to zero holes.
    #[test]
    fn the_builtin_data_entries_and_their_constructors() {
        use BuiltinId as B;
        for (b, n) in [(B::BuiltinBool, 2), (B::BuiltinNat, 2), (B::BuiltinUnit, 1)] {
            match find_builtin_info(b) {
                Some(BuiltinDescriptor::Data(_, cs)) => assert_eq!(cs.len(), n),
                _ => panic!("{b:?} should be a BuiltinData"),
            }
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::DataName));
        }
        for b in [B::BuiltinTrue, B::BuiltinFalse, B::BuiltinZero, B::BuiltinSuc] {
            assert!(
                matches!(find_builtin_info(b), Some(BuiltinDescriptor::DataCons(_))),
                "{b:?} should be a BuiltinDataCons"
            );
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::ConName));
        }
    }

    /// Every `BuiltinPrim` in the table must carry its upstream `axioms` hook,
    /// because the hook is the only thing between `{-# BUILTIN NATPLUS f #-}`
    /// and binding an `f` that is not addition.  The three level primitives are
    /// the only ones whose upstream hook really is `const $ return ()`.
    #[test]
    fn every_nat_primitive_carries_a_verification_hook() {
        use BuiltinId as B;
        for b in [
            B::BuiltinNatPlus,
            B::BuiltinNatMinus,
            B::BuiltinNatTimes,
            B::BuiltinNatDivSucAux,
            B::BuiltinNatModSucAux,
            B::BuiltinNatEquals,
            B::BuiltinNatLess,
        ] {
            match find_builtin_info(b) {
                Some(BuiltinDescriptor::Prim(_, _, v)) => assert!(
                    v as usize != verify_nothing as *const () as usize,
                    "{b:?} must verify its equations"
                ),
                _ => panic!("{b:?} should be a BuiltinPrim"),
            }
            assert_eq!(builtin_kind_of_name(b), Some(KindOfName::PrimName));
        }
    }

    #[test]
    fn the_untyped_builtins_are_the_three_literal_overloads() {
        assert!(is_untyped_builtin(BuiltinId::BuiltinFromNat));
        assert!(is_untyped_builtin(BuiltinId::BuiltinFromNeg));
        assert!(is_untyped_builtin(BuiltinId::BuiltinFromString));
        assert!(!is_untyped_builtin(BuiltinId::BuiltinNat));
    }
}

/* -------------------------------------------------------------------------- */
/* Agda.Builtin.Cubical.Equiv                                                 */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// requireCubical CWithoutGlue >> runNamesT [] (
///   hPi' "l"  (el $ cl primLevel) $ \ a ->
///   hPi' "l'" (el $ cl primLevel) $ \ b ->
///   nPi' "A" (sort . tmSort <$> a) $ \ bA ->
///   nPi' "B" (sort . tmSort <$> b) $ \ bB ->
///   ((sort . tmSort) <$> (cl primLevelMax <@> a <@> b)))
/// ```
///
/// `_≃_`'s type, and *all* that `{-# BUILTIN EQUIV #-}` constrains: the hook
/// upstream pairs it with is `const $ const $ return ()`.  Note the two
/// `nPi'`s — `A` and `B` are **visible**, which is what makes `A ≃ B` write the
/// way it does; making them hidden here would accept a differently-shaped `_≃_`
/// and every later `primEquiv <@> bA <@> bB` would be applying a visible
/// argument to a hidden binder.
fn t_equiv(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("l", lvl, |b, la| {
        let lvl = t_level(b.tc)?;
        b.hpi("l'", lvl, |b, lb| {
            let lav = b.var(la);
            let set_a = set_of_level(b, lav);
            b.npi("A", set_a, |b, _ba| {
                let lbv = b.var(lb);
                let set_b = set_of_level(b, lbv);
                b.npi("B", set_b, |b, _bb| {
                    let (lav, lbv) = (b.var(la), b.var(lb));
                    let m = level_max(b, lav, lbv)?;
                    Ok(set_of_level(b, m))
                })
            })
        })
    })
}

/// ```haskell
/// requireCubical CWithoutGlue >> runNamesT [] (
///   hPi' "l"  (el $ cl primLevel) $ \ a ->
///   hPi' "l'" (el $ cl primLevel) $ \ b ->
///   hPi' "A" (sort . tmSort <$> a) $ \ bA ->
///   hPi' "B" (sort . tmSort <$> b) $ \ bB ->
///   el' (cl primLevelMax <@> a <@> b) (cl primEquiv <#> a <#> b <@> bA <@> bB) -->
///   (el' a bA --> el' b bB))
/// ```
///
/// `equivFun`'s type.  Here `A` and `B` are `hPi'`, where `_≃_`'s are `nPi'`:
/// the two signatures genuinely differ and each is transcribed as written.
/// `prim^unglue`'s `φ = i1` equation applies this term with four implicit
/// arguments and two explicit ones, in that order, taking their hiding off its
/// own spine — so a mistake here shows up there as an ill-formed application
/// rather than as a wrong value.
fn t_equiv_fun(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let equiv = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinEquiv)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("l", lvl, |b, la| {
        let lvl = t_level(b.tc)?;
        b.hpi("l'", lvl, |b, lb| {
            let lav = b.var(la);
            let set_a = set_of_level(b, lav);
            b.hpi("A", set_a, |b, ba| {
                let lbv = b.var(lb);
                let set_b = set_of_level(b, lbv);
                b.hpi("B", set_b, |b, bb| {
                    // `cl primEquiv <#> a <#> b <@> bA <@> bB`
                    let lav = b.var(la);
                    let x = b.happ(equiv, lav);
                    let lbv = b.var(lb);
                    let x = b.happ(x, lbv);
                    let bav = b.var(ba);
                    let x = b.app(x, bav);
                    let bbv = b.var(bb);
                    let x = b.app(x, bbv);
                    let (lav, lbv) = (b.var(la), b.var(lb));
                    let m = level_max(b, lav, lbv)?;
                    let dom = b.el_at(m, x);
                    let (lav, bav) = (b.var(la), b.var(ba));
                    let a_ty = b.el_at(lav, bav);
                    let (lbv, bbv) = (b.var(lb), b.var(bb));
                    let b_ty = b.el_at(lbv, bbv);
                    let inner = b.arrow(a_ty, b_ty);
                    Ok(b.arrow(dom, inner))
                })
            })
        })
    })
}

/// `cl primSigma <#> la <#> lb <@> bA <@> lam "a" (\ a -> cl primPath <#> lb
/// <#> bB <@> (f <@> a) <@> b)`: the fibre of `f` over `b`, as a term.  All
/// arguments are terms at the builder's current depth.
fn fiber_term(
    b: &mut Build<'_, '_>,
    la: TermId,
    lb: TermId,
    ba: TermId,
    bb: TermId,
    f: TermId,
    y: TermId,
) -> TCM<TermId> {
    let sigma = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinSigma)?;
    let path = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinPath)?;
    let (lb_o, bb_o, f_o, y_o) = (b.open(lb), b.open(bb), b.open(f), b.open(y));
    let fam = b.lam("a", |b, a| {
        let (lbv, bbv, fv, yv) = (b.get(lb_o), b.get(bb_o), b.get(f_o), b.get(y_o));
        let av = b.var(a);
        let fa = b.app(fv, av);
        let t = b.happ(path, lbv);
        let t = b.happ(t, bbv);
        let t = b.app(t, fa);
        Ok(b.app(t, yv))
    })?;
    let t = b.happ(sigma, la);
    let t = b.happ(t, lb);
    let t = b.app(t, ba);
    Ok(b.app(t, fam))
}

/// `builtinEquivProof`'s type (`Rules/Builtin.hs:181`):
///
/// ```haskell
/// hPi' "l" (el $ cl primLevel) $ \ la ->
/// hPi' "l'" (el $ cl primLevel) $ \ lb ->
/// nPi' "A" (sort . tmSort <$> la) $ \ bA ->
/// nPi' "B" (sort . tmSort <$> lb) $ \ bB ->
/// nPi' "e" (el' (cl primLevelMax <@> la <@> lb)
///               (cl primEquiv <#> la <#> lb <@> bA <@> bB)) $ \ e -> do
/// nPi' "b" (el' lb bB) $ \ b -> do
///  let f = cl primEquivFun <#> la <#> lb <#> bA <#> bB <@> e
///      lub = cl primLevelMax <@> la <@> lb
///      fiber = el' lub (cl primSigma <#> la <#> lb <@> bA
///                        <@> lam "a" (\ a -> cl primPath <#> lb <#> bB <@> (f <@> a) <@> b))
///  nPi' "φ" (cl tinterval) $ \ phi ->
///    nPi' "f" (pPi' "o" phi (\ o -> fiber)) $ \ pfib ->
///      el' lub (cl primSub <#> lub <#> fmap unEl fiber <@> phi <@> pfib)
/// ```
fn t_equiv_proof(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let equiv = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinEquiv)?;
    let equiv_fun = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinEquivFun)?;
    let sub = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinSub)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("l", lvl, |b, la| {
        let lvl = t_level(b.tc)?;
        b.hpi("l'", lvl, |b, lb| {
            let lav = b.var(la);
            let set_a = set_of_level(b, lav);
            b.npi("A", set_a, |b, ba| {
                let lbv = b.var(lb);
                let set_b = set_of_level(b, lbv);
                b.npi("B", set_b, |b, bb| {
                    let (lav, lbv, bav, bbv) = (b.var(la), b.var(lb), b.var(ba), b.var(bb));
                    let x = b.happ(equiv, lav);
                    let x = b.happ(x, lbv);
                    let x = b.app(x, bav);
                    let x = b.app(x, bbv);
                    let m = level_max(b, lav, lbv)?;
                    let e_ty = b.el_at(m, x);
                    b.npi("e", e_ty, |b, e| {
                        let (lbv, bbv) = (b.var(lb), b.var(bb));
                        let b_ty = b.el_at(lbv, bbv);
                        b.npi("b", b_ty, |b, y| {
                            let fiber = |b: &mut Build<'_, '_>| -> TCM<(TermId, TermId)> {
                                let (lav, lbv, bav, bbv, ev, yv) = (
                                    b.var(la),
                                    b.var(lb),
                                    b.var(ba),
                                    b.var(bb),
                                    b.var(e),
                                    b.var(y),
                                );
                                let f = b.happ(equiv_fun, lav);
                                let f = b.happ(f, lbv);
                                let f = b.happ(f, bav);
                                let f = b.happ(f, bbv);
                                let f = b.app(f, ev);
                                let lub = level_max(b, lav, lbv)?;
                                let fib = fiber_term(b, lav, lbv, bav, bbv, f, yv)?;
                                Ok((lub, fib))
                            };
                            let ti = prim_interval_type(b.tc)?;
                            b.npi("φ", ti, |b, phi| {
                                let phiv = b.var(phi);
                                let dom = cubical_ppi(b, "o", phiv, |b, _o| {
                                    let (lub, fib) = fiber(b)?;
                                    Ok(b.el_at(lub, fib))
                                })?;
                                b.npi("f", dom, |b, pfib| {
                                    let (lub, fib) = fiber(b)?;
                                    let (phiv, pv) = (b.var(phi), b.var(pfib));
                                    let t = b.happ(sub, lub);
                                    let t = b.happ(t, fib);
                                    let t = b.app(t, phiv);
                                    let t = b.app(t, pv);
                                    Ok(b.el_at(lub, t))
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

/// `builtinTranspProof`'s type (`Rules/Builtin.hs:201`):
///
/// ```haskell
/// hPi' "l" (el $ cl primLevel) $ \ la -> do
/// nPi' "e" (cl tinterval --> (sort . tmSort <$> la)) $ \ e -> do
/// let lb = la; bA = e <@> cl primIZero; bB = e <@> cl primIOne
/// nPi' "φ" (cl tinterval) $ \ phi -> do
/// nPi' "a" (pPi' "o" phi (\ _ -> el' la bA)) $ \ a -> do
/// let f = cl primTrans <#> lam "i" (\ _ -> la) <@> e <@> cl primIZero
///     z = ilam "o" $ \ o -> f <@> (a <@> o)
/// nPi' "b" (el's lb (cl primSub <#> lb <@> bB <@> phi <@> z)) $ \ b' -> do
/// let b = cl primSubOut <#> lb <#> bB <#> phi <#> z <@> b'
///     fiber = el' la (cl primSigma <#> la <#> lb <@> bA
///                      <@> lam "a" (\ a -> cl primPath <#> lb <#> bB <@> (f <@> a) <@> b))
/// fiber
/// ```
fn t_transp_proof(tc: &mut Tc<'_>) -> TCM<Type> {
    require_cubical(tc, common::Cubical::CWithoutGlue)?;
    let sub = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinSub)?;
    let sub_out = crate::monad::builtin::get_primitive_term_(tc, PrimitiveId::PrimSubOut)?;
    let trans = crate::monad::builtin::get_primitive_term_(tc, PrimitiveId::PrimTrans)?;
    let iz = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let io = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let mut b = Build::new(tc);
    let lvl = t_level(b.tc)?;
    b.hpi("l", lvl, |b, la| {
        let ti = prim_interval_type(b.tc)?;
        let lav = b.var(la);
        let set_a = set_of_level(b, lav);
        let fam_ty = b.arrow(ti, set_a);
        b.npi("e", fam_ty, |b, e| {
            let ti = prim_interval_type(b.tc)?;
            b.npi("φ", ti, |b, phi| {
                let phiv = b.var(phi);
                let dom = cubical_ppi(b, "o", phiv, |b, _o| {
                    let (lav, ev) = (b.var(la), b.var(e));
                    let ba = b.app(ev, iz);
                    Ok(b.el_at(lav, ba))
                })?;
                b.npi("a", dom, |b, a| {
                    // `f` and `z`, rebuilt at whatever depth they are used.
                    let f_at = |b: &mut Build<'_, '_>| -> TCM<TermId> {
                        let lav = b.var(la);
                        let la_o = b.open(lav);
                        let lfam = b.lam("i", |b, _| Ok(b.get(la_o)))?;
                        let ev = b.var(e);
                        let t = b.happ(trans, lfam);
                        let t = b.app(t, ev);
                        Ok(b.app(t, iz))
                    };
                    let z_at = |b: &mut Build<'_, '_>| -> TCM<TermId> {
                        let f = f_at(b)?;
                        let f_o = b.open(f);
                        b.ilam("o", |b, o| {
                            let fv = b.get(f_o);
                            let av = b.var(a);
                            let ov = b.var(o);
                            let ao = b.app(av, ov);
                            Ok(b.app(fv, ao))
                        })
                    };
                    let (lbv, ev, phiv) = (b.var(la), b.var(e), b.var(phi));
                    let bb = b.app(ev, io);
                    let z = z_at(b)?;
                    let t = b.happ(sub, lbv);
                    let t = b.app(t, bb);
                    let t = b.app(t, phiv);
                    let t = b.app(t, z);
                    let b_ty = b.els_at(lbv, t);
                    b.npi("b", b_ty, |b, bp| {
                        let (lav, ev, phiv, bpv) = (b.var(la), b.var(e), b.var(phi), b.var(bp));
                        let ba = b.app(ev, iz);
                        let bb = b.app(ev, io);
                        let z = z_at(b)?;
                        let y = b.happ(sub_out, lav);
                        let y = b.happ(y, bb);
                        let y = b.happ(y, phiv);
                        let y = b.happ(y, z);
                        let y = b.app(y, bpv);
                        let f = f_at(b)?;
                        let fib = fiber_term(b, lav, lav, ba, bb, f, y)?;
                        Ok(b.el_at(lav, fib))
                    })
                })
            })
        })
    })
}

/// `cl primLevelMax <@> a <@> b`.
fn level_max(b: &mut Build<'_, '_>, x: TermId, y: TermId) -> TCM<TermId> {
    let f = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinLevelMax)?;
    let t = b.app(f, x);
    Ok(b.app(t, y))
}

/// `sort . tmSort <$> l`: `Set l`, as a type.
fn set_of_level(b: &mut Build<'_, '_>, l: TermId) -> Type {
    let s = b.tm_sort(l);
    b.sort_as_type(s)
}
