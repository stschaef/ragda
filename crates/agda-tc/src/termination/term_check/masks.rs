//! `--without-K`'s masks: `setResultMask` and `argumentMasksForPath`
//! (`Agda.Termination.TermCheck`, issue #1023).
//!
//! With `--without-K` the termination checker "disregards all arguments (and
//! the result) which are not of data or record type".  `--cubical` and
//! `--cubical-compatible` both *imply* `--without-K`
//! (`impliedPragmaOptions`), so every cubical file goes through here.
//!
//! # Which way a wrong mask goes
//!
//! This is the one thing to keep straight, and it is what makes the module
//! implementable at all without matching upstream equation for equation.
//!
//! A mask is `true` for "ignore this argument".  Every consumer of the mask —
//! [`compare_term_inner`](super::compare_term_inner),
//! [`compare_var`](super::compare_var),
//! [`compare_var_var`](super::compare_var_var) — answers
//! [`Order::Unknown`](crate::termination::Order) when the mask is set, where
//! the unmasked answer is `Le` or `Decr k`.  `Unknown` is the zero of the
//! semiring the criterion is computed over: it is *less* evidence, never more.
//! So
//!
//! > **masking more than upstream can only reject more; masking less than
//! > upstream can accept programs Agda rejects.**
//!
//! Every "I cannot work this out" path in this module therefore returns
//! `true` (mask), and the infinite tail of [`MaskArgs`] is `true` wherever the
//! computation stops early — which is exactly what upstream's own
//! `ListInf.pad ds True` does at the end of `argumentMasksForPath`.
//!
//! The result mask is the same direction one level up: `terSetMaskResult True`
//! makes `termDef` run the whole body under `terUnguarded`, i.e. with *no*
//! guardedness, which again can only reject more.
//!
//! # What is not ported, and what it costs
//!
//! * **Path types are stripped** (`tele_view`), as upstream's `telViewPath` does.  The rest of
//!   this bullet is the history: upstream uses `telViewPath`, which
//!   presents `PathP A x y` as `(i : I) → A i` and therefore looks at `A i`
//!   when deciding whether the argument is of data type.  This module used
//!   [`crate::coverage::split::pi_view`], which is `telViewUpTo (-1)` with
//!   reduction but *without* the path case, so a path-typed argument reduces
//!   to a `Def` for `PATH`/`PATHP`, which is neither data nor record, and is
//!   **masked**.  Upstream may leave it unmasked.  More masking: rejects
//!   more, accepts nothing new.  A function that is structurally recursive on
//!   a path argument was therefore refused here and accepted by Agda.
//! * **The copattern-projection branch is not ported**, because `getDefType`
//!   is not in this port.  When the `(name, [projection])` pair has a
//!   non-empty projection path, the masks of the *leading* arguments are
//!   still computed exactly, and everything from the projection slot onwards
//!   is masked.  (The projection slot itself is forced unmasked by
//!   `maskNonDataArgs`'s `mask p@ProjP{} _ = Masked False p`, which
//!   [`super::term_clause`] applies after this, so the two agree there.)
//!   Again: more masking.
//!
//!   **Keep it that way: it is what the reference binary does.**  The
//!   `~/agda` source tree's `argumentMasksForPath` does follow the
//!   projection (`(d : path')`, `TermCheck.hs:597-611`), but the installed
//!   `agda` 2.9.0 predates that and rejects `Succeed/Issue1680` (`agda -v
//!   term:30`: `comparing term n to pattern (((S n))) results in ?`).  The
//!   branch was ported twice (once in 087ee4d2) and taken back twice; with
//!   it, `scripts/term-mask-oracle.sh`'s `RejCopatternDataArgNoK` is
//!   WRONG-ACCEPT.  Parity is with the binary.
//! * **`isSizeType`** is the second disjunct of upstream's
//!   `checkArgumentTypes`.  It is omitted because it is *subsumed*: `Size` and
//!   `Size< i` are a postulate and a primitive respectively, so
//!   `isDataOrRecord` already answers `Nothing` for both and the first
//!   disjunct already fires.  Nothing is lost, and sized types are out of
//!   scope for this port anyway.
//! * **`inConcreteOrAbstractMode`** (issue #8674) is not ported, and
//!   [`is_data_or_record`] therefore does **not** see through
//!   [`Defn::AbstractDefn`].  Upstream computes the masks in the *defining*
//!   function's abstract mode precisely so that an `abstract data` is visible
//!   and its arguments are not masked.  Seeing through it unconditionally —
//!   which is what [`super::the_def`] does, and what `ignoreAbstractMode`
//!   means — would mask *less* than upstream in the one direction that can
//!   accept a non-terminating program, so this module deliberately uses the
//!   unstripped `Defn`.

use crate::monad::base::Tc;
use crate::monad::state::Defn;
use crate::syntax_internal::{QNameId, Telescope, Term, Type};

use super::super::monad::MaskArgs;

/// `setResultMask`, as its `Bool`.
///
/// ```haskell
/// setResultMask t cont = do
///   d <- liftTCM $ do
///     TelV tel core <- telViewPath t
///     addContext tel $ isNothing <.> isDataOrRecord . unEl $ core
///   terSetMaskResult d cont
/// ```
///
/// `true` means "the result type is not a data or record type, so ignore
/// guardedness".  Reader: [`super::term_def`], which wraps the whole body
/// extraction in [`TerM::unguarded`](super::super::monad::TerM::unguarded)
/// when this is `true`.
pub(super) fn set_result_mask(tc: &mut Tc<'_>, t: Type) -> bool {
    let Some((tel, core)) = tele_view(tc, t) else {
        // The reduction failed.  "Not data or record" is the masking answer.
        return true;
    };
    tc.add_context_tele(&tel, |tc| !is_data_or_record(tc, core))
}

/// `argumentMasksForPath t path`.
///
/// ```haskell
/// argumentMasksForPath t path = do
///   TelV tel core <- telViewPath t
///   ds <- checkArgumentTypes tel
///   case path of
///     []        -> return (ListInf.pad ds True)
///     (d : path') -> …
/// ```
///
/// The `path` argument is the clause's leading **copattern projection path**,
/// not a path *type*; see the module header for why the `(d : path')` branch
/// degenerates to `ListInf.pad ds True` here, and why that is the safe
/// degeneration.
///
/// Reader: [`super::build_node_map`] stores the result per
/// `(name, [projection])` pair, and [`super::term_clause`] looks it up for the
/// clause it is about to mask.
pub(super) fn argument_masks_for_path(
    tc: &mut Tc<'_>,
    t: Type,
    _path: &[QNameId],
) -> MaskArgs {
    let Some((tel, _core)) = tele_view(tc, t) else {
        // `ListInf.repeat True`: mask everything.
        return MaskArgs::repeat(true);
    };
    let ds = check_argument_types(tc, &tel);
    // `ListInf.pad ds True`.  The tail is upstream's own, and it is the
    // masking value: an argument the type does not account for (a variadic
    // spine, an over-applied definition) provides no structural descent.
    MaskArgs::new(ds, true)
}

/// `checkArgumentTypes tel`.
///
/// ```haskell
/// checkArgumentTypes EmptyTel = return []
/// checkArgumentTypes (ExtendTel dom atel) = do
///   TelV tel2 t <- telViewPath $ unDom dom
///   d <- addContext tel2 $
///     (isNothing <$> isDataOrRecord (unEl t)) `or2M` (isJust <$> isSizeType t)
///   underAbstraction dom atel $ \tel -> (d:) <$> checkArgumentTypes tel
/// ```
///
/// Upstream's recursion goes under one binder per entry; here the entries are
/// a `Vec` and the context extension is rebuilt per entry, so this is a loop.
/// Entry `k`'s domain lives under the first `k` entries — getting that wrong
/// would not crash, it would reduce the domain in the wrong context, so the
/// prefix is spelled out rather than accumulated in a `&mut`.
fn check_argument_types(tc: &mut Tc<'_>, tel: &Telescope) -> Vec<bool> {
    let mut out = Vec::with_capacity(tel.entries.len());
    for k in 0..tel.entries.len() {
        let prefix = Telescope {
            entries: tel.entries[..k].to_vec(),
        };
        let dom = *tc.st.terms.dom(tel.entries[k].dom);
        let Some(sort) = dom.sort else {
            // A `Dom' Term Term` in a telescope should not happen; if it does,
            // there is no type to classify, so mask.
            out.push(true);
            continue;
        };
        let dom_ty = Type {
            sort,
            term: dom.value,
        };
        let d = tc.add_context_tele(&prefix, |tc| match tele_view(tc, dom_ty) {
            None => true,
            Some((tel2, core)) => tc.add_context_tele(&tel2, |tc| !is_data_or_record(tc, core)),
        });
        out.push(d);
    }
    out
}

/// `telViewPath` (`Telescope.hs:470`), **with** the path case:
/// `PathP A x y` is read as `(i : I) → A i`, so the core of a path-typed
/// definition is its line's codomain.  `rules::lhs::tel_view_up_to_path_boundary`
/// with no bound, the boundary dropped.
///
/// This used to stop at the path, which masked the *result* of every
/// path-typed definition (the core `PathP …` is not data) and so ran a
/// coinductive path definition — `tail (g i) = g i` at `c ≡ c` for a stream
/// `c` (`test/Succeed/Issue2799`) — with no guardedness at all.  Upstream's
/// own view is what decides "of data type" here, so matching it is neither
/// more nor less masking than upstream.
///
/// `None` when the reduction raised — a blocked meta, a `__IMPOSSIBLE__`
/// shape — and every caller turns `None` into "mask".
fn tele_view(tc: &mut Tc<'_>, t: Type) -> Option<(Telescope, Type)> {
    crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, t)
        .ok()
        .map(|(tel, core, _)| (tel, core))
}

/// `isDataOrRecord`.  **Precondition: the term is reduced**, which
/// [`tele_view`] guarantees for the core it returns.
///
/// ```haskell
/// isDataOrRecord = \case
///   Def d _ -> fmap (d,) <$> isDataOrRecordType d
///   _       -> return Nothing
/// isDataOrRecordType d = theDef <$> getConstInfo d >>= \case
///   Record{} -> …Just…; Datatype{} -> Just IsData; _ -> Nothing
/// ```
///
/// Note the deliberate absence of an `AbstractDefn` strip; see the module
/// header's last bullet.
fn is_data_or_record(tc: &Tc<'_>, core: Type) -> bool {
    let Term::Def(d, _) = tc.st.terms.term(core.term) else {
        return false;
    };
    matches!(
        tc.st
            .def_id(d)
            .and_then(|i| tc.st.definition(i))
            .map(|x| &x.the_def),
        Some(Defn::Datatype(_)) | Some(Defn::Record(_))
    )
}
