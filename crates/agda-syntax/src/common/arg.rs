//! Argument decoration: the information attached to every function argument.

use super::cohesion::{Cohesion, LensCohesion};
use super::free_variables::{unknown_free_variables, FreeVariables, LensFreeVariables};
use super::hiding::{pretty_hiding, Hiding, LensHiding, WithHiding};
use super::lock::{
    default_annotation, Annotation, LensAnnotation, LensLock, LensRewriteAnn, Lock, RewriteAnn,
};
use super::modality::*;
use super::origin::{LensOrigin, Origin};
use super::pretty::{parens, Doc, Pretty};
use super::polarity::{LensModalPolarity, PolarityModality};
use super::quantity::{LensQuantity, Quantity};
use super::relevance::{irrelevant, LensRelevance, Relevance};
use super::support::{Decoration, Null};
use crate::position::{fuse_ranges, HasRange, KillRange, Range, SetRange};

/* -------------------------------------------------------------------------- */
/* ArgInfo                                                                    */
/* -------------------------------------------------------------------------- */

/// A function argument can be hidden and/or irrelevant.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct ArgInfo {
    pub hiding: Hiding,
    pub modality: Modality,
    pub origin: Origin,
    pub free_variables: FreeVariables,
    /// Sometimes we want a different kind of binder/pi-type, without it
    /// supporting any of the `Modality` interface.
    pub annotation: Annotation,
}

/// `defaultArgInfo`.
pub fn default_arg_info() -> ArgInfo {
    ArgInfo {
        hiding: Hiding::NotHidden,
        modality: default_modality(),
        origin: Origin::UserWritten,
        free_variables: unknown_free_variables(),
        annotation: default_annotation(),
    }
}

/// `defaultIrrelevantArgInfo`.
pub fn default_irrelevant_arg_info() -> ArgInfo {
    let mut ai = default_arg_info();
    ai.set_relevance(irrelevant());
    ai
}

impl Default for ArgInfo {
    fn default() -> Self {
        default_arg_info()
    }
}

impl Null for ArgInfo {
    fn null(&self) -> bool {
        self.hiding.null() && self.modality.null() && self.annotation.null()
    }
}

impl HasRange for ArgInfo {
    /// The free variables carry no range.
    fn range(&self) -> Range {
        fuse_ranges([
            self.hiding.range(),
            self.modality.range(),
            self.origin.range(),
            self.annotation.range(),
        ])
    }
}

impl KillRange for ArgInfo {
    fn kill_range(self) -> Self {
        ArgInfo {
            hiding: self.hiding.kill_range(),
            modality: self.modality.kill_range(),
            origin: self.origin.kill_range(),
            free_variables: self.free_variables.kill_range(),
            annotation: self.annotation.kill_range(),
        }
    }
}

/// A lens to access the `ArgInfo` attribute in data structures.
pub trait LensArgInfo {
    fn get_arg_info(&self) -> ArgInfo;

    fn map_arg_info(&mut self, f: impl FnOnce(ArgInfo) -> ArgInfo);

    fn set_arg_info(&mut self, ai: ArgInfo) {
        self.map_arg_info(|_| ai);
    }
}

impl LensArgInfo for ArgInfo {
    fn get_arg_info(&self) -> ArgInfo {
        self.clone()
    }
    fn map_arg_info(&mut self, f: impl FnOnce(ArgInfo) -> ArgInfo) {
        *self = f(self.clone());
    }
}

impl LensHiding for ArgInfo {
    fn get_hiding(&self) -> Hiding {
        self.hiding
    }
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        self.hiding = f(self.hiding);
    }
}

impl LensModality for ArgInfo {
    fn get_modality(&self) -> Modality {
        self.modality.clone()
    }
    fn map_modality(&mut self, f: impl FnOnce(Modality) -> Modality) {
        self.modality = f(self.modality.clone());
    }
}

impl LensOrigin for ArgInfo {
    fn get_origin(&self) -> Origin {
        self.origin
    }
    fn map_origin(&mut self, f: impl FnOnce(Origin) -> Origin) {
        self.origin = f(self.origin);
    }
}

impl LensFreeVariables for ArgInfo {
    fn get_free_variables(&self) -> FreeVariables {
        self.free_variables.clone()
    }
    fn map_free_variables(&mut self, f: impl FnOnce(FreeVariables) -> FreeVariables) {
        self.free_variables = f(self.free_variables.clone());
    }
}

impl LensAnnotation for ArgInfo {
    fn get_annotation(&self) -> Annotation {
        self.annotation.clone()
    }
    fn set_annotation(&mut self, a: Annotation) {
        self.annotation = a;
    }
}

impl LensLock for ArgInfo {
    fn get_lock(&self) -> Lock {
        self.annotation.lock
    }
    fn map_lock(&mut self, f: impl FnOnce(Lock) -> Lock) {
        self.annotation.lock = f(self.annotation.lock);
    }
}

impl LensRewriteAnn for ArgInfo {
    fn get_rewrite_ann(&self) -> RewriteAnn {
        self.annotation.rewrite.clone()
    }
    fn map_rewrite_ann(&mut self, f: impl FnOnce(RewriteAnn) -> RewriteAnn) {
        self.annotation.rewrite = f(self.annotation.rewrite.clone());
    }
}

// Inherited through the modality.

impl LensRelevance for ArgInfo {
    fn get_relevance(&self) -> Relevance {
        get_relevance_mod(self)
    }
    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance) {
        map_relevance_mod(f, self);
    }
}

impl LensQuantity for ArgInfo {
    fn get_quantity(&self) -> Quantity {
        get_quantity_mod(self)
    }
    fn map_quantity(&mut self, f: impl FnOnce(Quantity) -> Quantity) {
        map_quantity_mod(f, self);
    }
}

impl LensCohesion for ArgInfo {
    fn get_cohesion(&self) -> Cohesion {
        get_cohesion_mod(self)
    }
    fn map_cohesion(&mut self, f: impl FnOnce(Cohesion) -> Cohesion) {
        map_cohesion_mod(f, self);
    }
}

impl LensModalPolarity for ArgInfo {
    fn get_modal_polarity(&self) -> PolarityModality {
        get_polarity_mod(self)
    }
    fn map_modal_polarity(&mut self, f: impl FnOnce(PolarityModality) -> PolarityModality) {
        map_polarity_mod(f, self);
    }
}

/* --- Default accessors, for types that reach their attributes through an
       ArgInfo. ------------------------------------------------------------- */

/// `getHidingArgInfo`.
pub fn get_hiding_arg_info<A: LensArgInfo>(a: &A) -> Hiding {
    a.get_arg_info().hiding
}

/// `setHidingArgInfo`.
pub fn set_hiding_arg_info<A: LensArgInfo>(h: Hiding, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.hiding = h;
        ai
    });
}

/// `mapHidingArgInfo`.
pub fn map_hiding_arg_info<A: LensArgInfo>(f: impl FnOnce(Hiding) -> Hiding, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.hiding = f(ai.hiding);
        ai
    });
}

/// `getModalityArgInfo`.
pub fn get_modality_arg_info<A: LensArgInfo>(a: &A) -> Modality {
    a.get_arg_info().modality
}

/// `setModalityArgInfo`.
pub fn set_modality_arg_info<A: LensArgInfo>(m: Modality, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.modality = m;
        ai
    });
}

/// `mapModalityArgInfo`.
pub fn map_modality_arg_info<A: LensArgInfo>(f: impl FnOnce(Modality) -> Modality, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.modality = f(ai.modality);
        ai
    });
}

/// `getOriginArgInfo`.
pub fn get_origin_arg_info<A: LensArgInfo>(a: &A) -> Origin {
    a.get_arg_info().origin
}

/// `setOriginArgInfo`.
pub fn set_origin_arg_info<A: LensArgInfo>(o: Origin, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.origin = o;
        ai
    });
}

/// `mapOriginArgInfo`.
pub fn map_origin_arg_info<A: LensArgInfo>(f: impl FnOnce(Origin) -> Origin, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.origin = f(ai.origin);
        ai
    });
}

/// `getFreeVariablesArgInfo`.
pub fn get_free_variables_arg_info<A: LensArgInfo>(a: &A) -> FreeVariables {
    a.get_arg_info().free_variables
}

/// `setFreeVariablesArgInfo`.
pub fn set_free_variables_arg_info<A: LensArgInfo>(fv: FreeVariables, a: &mut A) {
    a.map_arg_info(|mut ai| {
        ai.free_variables = fv;
        ai
    });
}

/// `mapFreeVariablesArgInfo`.
pub fn map_free_variables_arg_info<A: LensArgInfo>(
    f: impl FnOnce(FreeVariables) -> FreeVariables,
    a: &mut A,
) {
    a.map_arg_info(|mut ai| {
        ai.free_variables = f(ai.free_variables);
        ai
    });
}

/// Is this an inserted hidden argument?
pub fn is_inserted_hidden<A: LensHiding + LensOrigin>(a: &A) -> bool {
    a.get_hiding() == Hiding::Hidden && a.get_origin() == Origin::Inserted
}

/* -------------------------------------------------------------------------- */
/* Arg                                                                        */
/* -------------------------------------------------------------------------- */

/// A thing decorated with the information of the argument position it sits in.
///
/// # Deviation from the Haskell original
///
/// The field `unArg` is called `thing` here, uniformly with the other
/// decorations of this module ([`WithHiding`], `WithOrigin`, `Named`,
/// `Ranged`), so that [`Decoration::dget`] and the field access agree.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Arg<E> {
    pub info: ArgInfo,
    pub thing: E,
}

impl<E> Arg<E> {
    pub fn new(info: ArgInfo, thing: E) -> Self {
        Arg { info, thing }
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(E) -> B) -> Arg<B> {
        Arg {
            info: self.info,
            thing: f(self.thing),
        }
    }

    /// `unArg`.
    pub fn un_arg(&self) -> &E {
        &self.thing
    }
}

/// `defaultArg`.
pub fn default_arg<A>(a: A) -> Arg<A> {
    Arg::new(default_arg_info(), a)
}

impl<E> Decoration for Arg<E> {
    type Inner = E;
    type Mapped<B> = Arg<B>;

    fn dget(&self) -> &E {
        &self.thing
    }

    fn dmap<B>(self, f: impl FnOnce(E) -> B) -> Arg<B> {
        self.map(f)
    }
}

impl<A: HasRange> HasRange for Arg<A> {
    fn range(&self) -> Range {
        self.thing.range()
    }
}

impl<A: SetRange> SetRange for Arg<A> {
    fn set_range(self, r: Range) -> Self {
        self.map(|a| a.set_range(r))
    }
}

impl<A: KillRange> KillRange for Arg<A> {
    fn kill_range(self) -> Self {
        Arg {
            info: self.info.kill_range(),
            thing: self.thing.kill_range(),
        }
    }
}

impl<E> LensArgInfo for Arg<E> {
    fn get_arg_info(&self) -> ArgInfo {
        self.info.clone()
    }
    fn map_arg_info(&mut self, f: impl FnOnce(ArgInfo) -> ArgInfo) {
        self.info = f(self.info.clone());
    }
}

// The other lenses go through `LensArgInfo`, as upstream.

impl<E> LensHiding for Arg<E> {
    fn get_hiding(&self) -> Hiding {
        get_hiding_arg_info(self)
    }
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        map_hiding_arg_info(f, self);
    }
}

impl<E> LensModality for Arg<E> {
    fn get_modality(&self) -> Modality {
        get_modality_arg_info(self)
    }
    fn map_modality(&mut self, f: impl FnOnce(Modality) -> Modality) {
        map_modality_arg_info(f, self);
    }
}

impl<E> LensOrigin for Arg<E> {
    fn get_origin(&self) -> Origin {
        get_origin_arg_info(self)
    }
    fn map_origin(&mut self, f: impl FnOnce(Origin) -> Origin) {
        map_origin_arg_info(f, self);
    }
}

impl<E> LensFreeVariables for Arg<E> {
    fn get_free_variables(&self) -> FreeVariables {
        get_free_variables_arg_info(self)
    }
    fn map_free_variables(&mut self, f: impl FnOnce(FreeVariables) -> FreeVariables) {
        map_free_variables_arg_info(f, self);
    }
}

impl<E> LensAnnotation for Arg<E> {
    fn get_annotation(&self) -> Annotation {
        self.info.get_annotation()
    }
    fn set_annotation(&mut self, a: Annotation) {
        self.info.set_annotation(a);
    }
}

impl<E> LensLock for Arg<E> {
    fn get_lock(&self) -> Lock {
        self.info.get_lock()
    }
    fn map_lock(&mut self, f: impl FnOnce(Lock) -> Lock) {
        self.info.map_lock(f);
    }
}

impl<E> LensRewriteAnn for Arg<E> {
    fn get_rewrite_ann(&self) -> RewriteAnn {
        self.info.get_rewrite_ann()
    }
    fn map_rewrite_ann(&mut self, f: impl FnOnce(RewriteAnn) -> RewriteAnn) {
        self.info.map_rewrite_ann(f);
    }
}

// Since we have `LensModality`, we get relevance and friends by default.

impl<E> LensRelevance for Arg<E> {
    fn get_relevance(&self) -> Relevance {
        get_relevance_mod(self)
    }
    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance) {
        map_relevance_mod(f, self);
    }
}

impl<E> LensQuantity for Arg<E> {
    fn get_quantity(&self) -> Quantity {
        get_quantity_mod(self)
    }
    fn map_quantity(&mut self, f: impl FnOnce(Quantity) -> Quantity) {
        map_quantity_mod(f, self);
    }
}

impl<E> LensCohesion for Arg<E> {
    fn get_cohesion(&self) -> Cohesion {
        get_cohesion_mod(self)
    }
    fn map_cohesion(&mut self, f: impl FnOnce(Cohesion) -> Cohesion) {
        map_cohesion_mod(f, self);
    }
}

impl<E> LensModalPolarity for Arg<E> {
    fn get_modal_polarity(&self) -> PolarityModality {
        get_polarity_mod(self)
    }
    fn map_modal_polarity(&mut self, f: impl FnOnce(PolarityModality) -> PolarityModality) {
        map_polarity_mod(f, self);
    }
}

/// Relevance is not printed in general, only in function types and record
/// fields; the hiding, on the other hand, always is.
impl<E: Pretty> Pretty for Arg<E> {
    fn pretty_prec(&self, p: i32) -> Doc {
        // A hidden or instance argument is already bracketed, so its payload
        // needs no parentheses of its own.
        let p2 = if super::hiding::visible(self) { p } else { 0 };
        let substitution = self.info.origin == Origin::Substitution;
        let local_parens = move |d: Doc| if substitution { parens(d) } else { d };
        pretty_hiding(self, local_parens, self.thing.pretty_prec(p2))
    }
}

/// `unArgKeepHiding`.
pub fn un_arg_keep_hiding<A>(arg: Arg<A>) -> WithHiding<A> {
    WithHiding::new(arg.info.hiding, arg.thing)
}

/// `xs `withArgsFrom` args` translates `xs` into a list of `Arg`s, using the
/// elements of `args` to fill in the non-payload fields.
///
/// # Panics
/// The two lists must have equal length, as upstream's `zipWith` precondition
/// demands; here that is checked.
pub fn with_args_from<A, B>(xs: Vec<A>, args: &[Arg<B>]) -> Vec<Arg<A>> {
    assert_eq!(
        xs.len(),
        args.len(),
        "withArgsFrom: lists of different length"
    );
    xs.into_iter()
        .zip(args)
        .map(|(x, arg)| Arg::new(arg.info.clone(), x))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::quantity::{has_quantity0, zero_quantity};
    use super::super::relevance::is_irrelevant;

    #[test]
    fn the_default_arg_info_is_visible_relevant_and_unrestricted() {
        let ai = default_arg_info();
        assert_eq!(ai.hiding, Hiding::NotHidden);
        assert_eq!(ai.origin, Origin::UserWritten);
        assert!(ai.null());
        assert!(!is_irrelevant(&ai));
        assert!(!has_quantity0(&ai));
        // The free variables are not part of nullity, and the default is
        // "unknown", which is not null.
        assert_eq!(ai.free_variables, FreeVariables::UnknownFVs);
    }

    #[test]
    fn default_irrelevant_arg_info_is_irrelevant() {
        assert!(is_irrelevant(&default_irrelevant_arg_info()));
    }

    #[test]
    fn lenses_on_arg_reach_through_the_arg_info_and_the_modality() {
        let mut a = default_arg(7u8);
        a.set_hiding(Hiding::Hidden);
        a.set_quantity(zero_quantity());
        assert_eq!(a.get_hiding(), Hiding::Hidden);
        assert!(has_quantity0(&a));
        assert!(has_quantity0(&a.info));
        assert!(has_quantity0(&a.info.modality));
        assert_eq!(*a.un_arg(), 7);
    }

    #[test]
    fn the_rewrite_annotation_reaches_through_the_arg_info() {
        let mut a = default_arg(1u8);
        assert!(!super::super::lock::is_rewrite(&a));
        a.set_rewrite_ann(RewriteAnn::IsRewrite(Range::None));
        assert!(super::super::lock::is_rewrite(&a));
        assert!(super::super::lock::is_rewrite(&a.info));
        assert!(!a.info.null());
    }

    #[test]
    fn inserted_hidden_needs_both_hidden_and_inserted() {
        let mut a = default_arg(());
        a.set_hiding(Hiding::Hidden);
        assert!(!is_inserted_hidden(&a));
        a.set_origin(Origin::Inserted);
        assert!(is_inserted_hidden(&a));
        a.set_hiding(Hiding::NotHidden);
        assert!(!is_inserted_hidden(&a));
    }

    #[test]
    fn with_args_from_copies_the_decorations() {
        let mut hidden = default_arg('a');
        hidden.set_hiding(Hiding::Hidden);
        let args = vec![hidden, default_arg('b')];
        let out = with_args_from(vec![1u8, 2u8], &args);
        assert_eq!(out[0].thing, 1);
        assert_eq!(out[0].get_hiding(), Hiding::Hidden);
        assert_eq!(out[1].get_hiding(), Hiding::NotHidden);
    }

    #[test]
    fn arg_ranges_come_from_the_payload() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(3, 1, 3)),
        );
        let a = default_arg(r.clone());
        assert_eq!(a.range(), r);
        assert!(a.kill_range().thing.is_none());
    }

    #[test]
    fn un_arg_keep_hiding_retains_only_the_hiding() {
        let mut a = default_arg(1u8);
        a.set_hiding(Hiding::Hidden);
        let w = un_arg_keep_hiding(a);
        assert_eq!(w.hiding, Hiding::Hidden);
        assert_eq!(w.thing, 1);
    }

    #[test]
    fn printing_wraps_the_payload_according_to_the_hiding() {
        use super::super::pretty::pretty_show;
        let mut a = default_arg("x");
        assert_eq!(pretty_show(&a), "x");
        a.set_hiding(Hiding::Hidden);
        assert_eq!(pretty_show(&a), "{x}");
        a.set_hiding(Hiding::NotHidden);
        a.set_origin(Origin::Substitution);
        assert_eq!(pretty_show(&a), "(x)");
    }
}
