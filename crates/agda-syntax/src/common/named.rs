//! Named arguments: `{x = e}`.

use super::arg::{default_arg_info, Arg, ArgInfo};
use super::hiding::{same_hiding, visible, LensHiding};
use super::origin::{Origin, WithOrigin};
use super::pretty::{mparens, sep, text, Doc, Pretty};
use super::ranged::Ranged;
use super::support::Decoration;
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::Symbol;

/* -------------------------------------------------------------------------- */
/* ArgName                                                                    */
/* -------------------------------------------------------------------------- */

/// Names in binders and arguments.
///
/// # Deviation from the Haskell original
///
/// Upstream `ArgName` is `String`; identifiers are interned [`Symbol`]s here.
pub type ArgName = Symbol;

/// `argNameToString`.
pub fn arg_name_to_string(x: ArgName) -> &'static str {
    x.as_str()
}

/// `stringToArgName`.
pub fn string_to_arg_name(s: &str) -> ArgName {
    agda_utils::intern(s)
}

/// `appendArgNames`.
pub fn append_arg_names(x: ArgName, y: ArgName) -> ArgName {
    agda_utils::intern(&format!("{}{}", x.as_str(), y.as_str()))
}

/* -------------------------------------------------------------------------- */
/* Named                                                                      */
/* -------------------------------------------------------------------------- */

/// Something potentially carrying a name.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Named<N, A> {
    pub name: Option<N>,
    pub thing: A,
}

/// Standard argument names: what the user wrote, with its range and origin.
pub type NamedName = WithOrigin<Ranged<ArgName>>;

/// Standard naming.
pub type Named_<A> = Named<NamedName, A>;

impl<N, A> Named<N, A> {
    pub fn new(name: Option<N>, thing: A) -> Self {
        Named { name, thing }
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Named<N, B> {
        Named {
            name: self.name,
            thing: f(self.thing),
        }
    }

    /// `namedThing`.
    pub fn named_thing(&self) -> &A {
        &self.thing
    }
}

/// `unnamed`.
pub fn unnamed<N, A>(a: A) -> Named<N, A> {
    Named {
        name: None,
        thing: a,
    }
}

/// `isUnnamed`.
pub fn is_unnamed<N, A>(x: Named<N, A>) -> Option<A> {
    match x.name {
        None => Some(x.thing),
        Some(_) => None,
    }
}

/// `named`.
pub fn named<N, A>(n: N, a: A) -> Named<N, A> {
    Named {
        name: Some(n),
        thing: a,
    }
}

/// `userNamed`.
pub fn user_named<A>(n: Ranged<ArgName>, a: A) -> Named_<A> {
    named(WithOrigin::new(Origin::UserWritten, n), a)
}

/// Equality of argument names modulo `Range` and `Origin`.
pub fn same_name(a: &NamedName, b: &NamedName) -> bool {
    a.thing.thing == b.thing.thing
}

impl<N, A> Decoration for Named<N, A> {
    type Inner = A;
    type Mapped<B> = Named<N, B>;

    fn dget(&self) -> &A {
        &self.thing
    }

    fn dmap<B>(self, f: impl FnOnce(A) -> B) -> Named<N, B> {
        self.map(f)
    }
}

impl<N, A: HasRange> HasRange for Named<N, A> {
    fn range(&self) -> Range {
        self.thing.range()
    }
}

impl<N, A: SetRange> SetRange for Named<N, A> {
    fn set_range(self, r: Range) -> Self {
        self.map(|a| a.set_range(r))
    }
}

impl<N: KillRange, A: KillRange> KillRange for Named<N, A> {
    fn kill_range(self) -> Self {
        Named {
            name: self.name.map(KillRange::kill_range),
            thing: self.thing.kill_range(),
        }
    }
}

impl<N, A: LensHiding> LensHiding for Named<N, A> {
    fn get_hiding(&self) -> super::hiding::Hiding {
        self.thing.get_hiding()
    }
    fn map_hiding(&mut self, f: impl FnOnce(super::hiding::Hiding) -> super::hiding::Hiding) {
        self.thing.map_hiding(f);
    }
}

impl<E: Pretty> Pretty for Named_<E> {
    fn pretty_prec(&self, p: i32) -> Doc {
        match bare_name_of(self) {
            Some(s) => mparens(
                p > 0,
                sep([
                    text(s.as_str()).beside_sp(text("=")),
                    self.thing.pretty(),
                ]),
            ),
            None => self.thing.pretty_prec(p),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The name lens                                                              */
/* -------------------------------------------------------------------------- */

/// Accessor/editor for the `nameOf` component.
///
/// # Deviation from the Haskell original
///
/// `lensNamed` is a van Laarhoven lens with an associated type family
/// `NameOf`; here it is a pair of methods plus an associated type.  The
/// Haskell default instance, which lifts the lens through any `Decoration`, is
/// written out for the one decoration that uses it ([`Arg`]).
pub trait LensNamed {
    /// The type of the name.
    type NameOf;

    /// `a ^. lensNamed`.
    fn get_name_of(&self) -> Option<&Self::NameOf>;

    /// `set lensNamed`.
    fn set_name_of(&mut self, n: Option<Self::NameOf>);

    /// `over lensNamed`.
    fn map_name_of(&mut self, f: impl FnOnce(Option<Self::NameOf>) -> Option<Self::NameOf>)
    where
        Self::NameOf: Clone,
    {
        let n = f(self.get_name_of().cloned());
        self.set_name_of(n);
    }
}

impl<A> LensNamed for Option<A> {
    type NameOf = A;

    fn get_name_of(&self) -> Option<&A> {
        self.as_ref()
    }

    fn set_name_of(&mut self, n: Option<A>) {
        *self = n;
    }
}

impl<N, A> LensNamed for Named<N, A> {
    type NameOf = N;

    fn get_name_of(&self) -> Option<&N> {
        self.name.as_ref()
    }

    fn set_name_of(&mut self, n: Option<N>) {
        self.name = n;
    }
}

impl<A: LensNamed> LensNamed for Arg<A> {
    type NameOf = A::NameOf;

    fn get_name_of(&self) -> Option<&A::NameOf> {
        self.thing.get_name_of()
    }

    fn set_name_of(&mut self, n: Option<A::NameOf>) {
        self.thing.set_name_of(n);
    }
}

/// `getNameOf`.
pub fn get_name_of<A: LensNamed>(a: &A) -> Option<&A::NameOf> {
    a.get_name_of()
}

/// `setNameOf`.
pub fn set_name_of<A: LensNamed>(n: Option<A::NameOf>, a: &mut A) {
    a.set_name_of(n);
}

/// `mapNameOf`.
pub fn map_name_of<A: LensNamed>(
    f: impl FnOnce(Option<A::NameOf>) -> Option<A::NameOf>,
    a: &mut A,
) where
    A::NameOf: Clone,
{
    a.map_name_of(f);
}

/// `bareNameOf`: the name without its range and origin.
pub fn bare_name_of<A: LensNamed<NameOf = NamedName>>(a: &A) -> Option<ArgName> {
    a.get_name_of().map(|n| n.thing.thing)
}

/// `bareNameWithDefault`.
pub fn bare_name_with_default<A: LensNamed<NameOf = NamedName>>(x: ArgName, a: &A) -> ArgName {
    bare_name_of(a).unwrap_or(x)
}

/// Equality of argument names of things modulo `Range` and `Origin`.
pub fn named_same<A, B>(a: &A, b: &B) -> bool
where
    A: LensNamed<NameOf = NamedName>,
    B: LensNamed<NameOf = NamedName>,
{
    match (a.get_name_of(), b.get_name_of()) {
        (None, None) => true,
        (Some(x), Some(y)) => same_name(x, y),
        _ => false,
    }
}

/// Does an argument `arg` fit the shape `dom` of the next expected argument?
///
/// The hiding has to match, and if the argument has a name it should match the
/// name of the domain.  `None` should be `__IMPOSSIBLE__`, so use as
/// `fitting_named_arg(arg, dom).expect("IMPOSSIBLE")`.
pub fn fitting_named_arg<A, D>(arg: &A, dom: &D) -> Option<bool>
where
    A: LensNamed<NameOf = NamedName> + LensHiding,
    D: LensNamed<NameOf = NamedName> + LensHiding,
{
    if !same_hiding(arg, dom) {
        return Some(false);
    }
    if visible(arg) {
        return Some(true);
    }
    match bare_name_of(arg) {
        None => Some(true),
        Some(x) => bare_name_of(dom).map(|y| x == y),
    }
}

/* -------------------------------------------------------------------------- */
/* NamedArg                                                                   */
/* -------------------------------------------------------------------------- */

/// Only hidden arguments can have names.
pub type NamedArg<A> = Arg<Named_<A>>;

/// Get the content of a `NamedArg`.
pub fn named_arg<A>(a: &NamedArg<A>) -> &A {
    &a.thing.thing
}

/// `defaultNamedArg`.
pub fn default_named_arg<A>(a: A) -> NamedArg<A> {
    unnamed_arg(default_arg_info(), a)
}

/// `unnamedArg`.
pub fn unnamed_arg<A>(info: ArgInfo, a: A) -> NamedArg<A> {
    Arg::new(info, unnamed(a))
}

/// The functor instance for `NamedArg` would be ambiguous, so it gets another
/// name here, as upstream.
pub fn update_named_arg<A, B>(f: impl FnOnce(A) -> B, a: NamedArg<A>) -> NamedArg<B> {
    a.map(|n| n.map(f))
}

/// The effectful version of [`update_named_arg`].
///
/// # Deviation from the Haskell original
///
/// `updateNamedArgA` is generic in the applicative; Rust has no such
/// abstraction, and every use site in Agda is in an error monad, so this is
/// specialised to [`Result`].
pub fn update_named_arg_a<A, B, E>(
    f: impl FnOnce(A) -> Result<B, E>,
    a: NamedArg<A>,
) -> Result<NamedArg<B>, E> {
    let info = a.info;
    let name = a.thing.name;
    let thing = f(a.thing.thing)?;
    Ok(Arg::new(info, Named { name, thing }))
}

/// `setNamedArg a b = updateNamedArg (const b) a`.
pub fn set_named_arg<A, B>(a: NamedArg<A>, b: B) -> NamedArg<B> {
    update_named_arg(|_| b, a)
}

/// `xs `withNamedArgsFrom` args`.
///
/// # Panics
/// The two lists must have equal length.
pub fn with_named_args_from<A, B>(xs: Vec<A>, args: &[NamedArg<B>]) -> Vec<NamedArg<A>> {
    assert_eq!(
        xs.len(),
        args.len(),
        "withNamedArgsFrom: lists of different length"
    );
    xs.into_iter()
        .zip(args)
        .map(|(x, arg)| {
            Arg::new(
                arg.info.clone(),
                Named {
                    name: arg.thing.name.clone(),
                    thing: x,
                },
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::hiding::Hiding;
    use super::super::ranged::unranged;

    fn name(s: &str) -> NamedName {
        WithOrigin::new(Origin::UserWritten, unranged(string_to_arg_name(s)))
    }

    #[test]
    fn names_compare_modulo_range_and_origin() {
        let a = WithOrigin::new(Origin::UserWritten, unranged(string_to_arg_name("x")));
        let b = WithOrigin::new(Origin::Inserted, unranged(string_to_arg_name("x")));
        assert!(same_name(&a, &b));
        assert!(!same_name(&a, &name("y")));
    }

    #[test]
    fn the_name_lens_reaches_through_arg_and_named() {
        let mut a: NamedArg<u8> = default_named_arg(3);
        assert_eq!(bare_name_of(&a), None);
        a.set_name_of(Some(name("x")));
        assert_eq!(bare_name_of(&a), Some(string_to_arg_name("x")));
        assert_eq!(
            bare_name_with_default(string_to_arg_name("y"), &a),
            string_to_arg_name("x")
        );
        assert_eq!(*named_arg(&a), 3);
        let b: NamedArg<u8> = default_named_arg(3);
        assert_eq!(
            bare_name_with_default(string_to_arg_name("y"), &b),
            string_to_arg_name("y")
        );
        assert!(!named_same(&a, &b));
        assert!(named_same(&b, &b));
    }

    #[test]
    fn a_visible_argument_fits_any_visible_domain() {
        let arg: NamedArg<u8> = default_named_arg(1);
        let dom: NamedArg<u8> = default_named_arg(2);
        assert_eq!(fitting_named_arg(&arg, &dom), Some(true));
    }

    #[test]
    fn hiding_must_match_for_an_argument_to_fit() {
        let mut arg: NamedArg<u8> = default_named_arg(1);
        arg.set_hiding(Hiding::Hidden);
        let dom: NamedArg<u8> = default_named_arg(2);
        assert_eq!(fitting_named_arg(&arg, &dom), Some(false));
    }

    #[test]
    fn a_named_hidden_argument_must_match_the_domain_name() {
        let mut arg: NamedArg<u8> = default_named_arg(1);
        arg.set_hiding(Hiding::Hidden);
        arg.set_name_of(Some(name("x")));
        let mut dom: NamedArg<u8> = default_named_arg(2);
        dom.set_hiding(Hiding::Hidden);
        dom.set_name_of(Some(name("x")));
        assert_eq!(fitting_named_arg(&arg, &dom), Some(true));
        dom.set_name_of(Some(name("y")));
        assert_eq!(fitting_named_arg(&arg, &dom), Some(false));
        // An unnamed domain for a named hidden argument is impossible.
        dom.set_name_of(None);
        assert_eq!(fitting_named_arg(&arg, &dom), None);
    }

    #[test]
    fn update_named_arg_preserves_the_decorations() {
        let mut a: NamedArg<u8> = default_named_arg(1);
        a.set_hiding(Hiding::Hidden);
        a.set_name_of(Some(name("x")));
        let b = update_named_arg(|x| x as u32 + 1, a);
        assert_eq!(*named_arg(&b), 2u32);
        assert_eq!(b.get_hiding(), Hiding::Hidden);
        assert_eq!(bare_name_of(&b), Some(string_to_arg_name("x")));
        let c = set_named_arg(b, 'z');
        assert_eq!(*named_arg(&c), 'z');
        assert_eq!(bare_name_of(&c), Some(string_to_arg_name("x")));
    }

    #[test]
    fn with_named_args_from_copies_names_and_info() {
        let mut a: NamedArg<u8> = default_named_arg(1);
        a.set_name_of(Some(name("x")));
        let args = vec![a, default_named_arg(2)];
        let out = with_named_args_from(vec!['p', 'q'], &args);
        assert_eq!(*named_arg(&out[0]), 'p');
        assert_eq!(bare_name_of(&out[0]), Some(string_to_arg_name("x")));
        assert_eq!(bare_name_of(&out[1]), None);
    }

    #[test]
    fn printing_shows_the_name_when_there_is_one() {
        use super::super::pretty::pretty_show;
        let mut a: Named_<u8> = unnamed(4);
        assert_eq!(pretty_show(&a), "4");
        a.set_name_of(Some(name("x")));
        assert_eq!(pretty_show(&a), "x = 4");
    }

    #[test]
    fn arg_names_concatenate() {
        let x = string_to_arg_name("foo");
        let y = string_to_arg_name("bar");
        assert_eq!(arg_name_to_string(append_arg_names(x, y)), "foobar");
    }
}
