//! ragda's `--rich-messages` only (`docs/rich-messages.md`): where the two
//! sides of a type mismatch first differ.  No counterpart upstream.
//!
//! The two sides are compared as they are printed, i.e. after whatever
//! reduction the message itself shows: a node is opened only when both
//! sides have the same shape there (the same head and the same number of
//! arguments, the same function-type arrow, the same binders), and the first
//! child whose printed text differs is followed down.  Where the shapes
//! disagree, or no child differs, that node is the mismatch.

use crate::common::aspect::{Aspects, OtherAspect};
use crate::common::pretty::{render, Pretty};
use crate::common::{Hiding, MaybePlaceholder};
use crate::concrete::{Expr, OpApp, TypedBinding};

/// One step from a node to one of its children, as a phrase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// The head of an application.
    Head,
    /// Argument `n` (from 1, as printed) of an application headed by `head`.
    Arg { n: usize, head: String, hiding: Hiding, name: Option<String> },
    /// Argument `n` (from 1) of operator `op`.
    OpArg { n: usize, op: String },
    /// The domain of a non-dependent function type.
    Domain,
    /// The codomain of a function type (dependent or not).
    Codomain,
    /// The type of the `n`th binder group (from 1) of a dependent function type.
    BinderType { n: usize, names: String },
}

impl Step {
    /// The phrase, e.g. `argument 2 of f`.
    pub fn phrase(&self) -> String {
        match self {
            Step::Head => "the head of the application".to_owned(),
            Step::Arg { n, head, hiding, name } => {
                let kind = match hiding {
                    Hiding::NotHidden => "",
                    Hiding::Hidden => "hidden ",
                    Hiding::Instance(_) => "instance ",
                };
                match name {
                    Some(x) => format!("the {kind}argument {x} of {head}"),
                    None => format!("{kind}argument {n} of {head}"),
                }
            }
            Step::OpArg { n, op } => format!("argument {n} of {op}"),
            Step::Domain => "the domain of the function type".to_owned(),
            Step::Codomain => "the codomain of the function type".to_owned(),
            Step::BinderType { names, .. } => format!("the type of {names}"),
        }
    }
}

/// Where `a` and `b` first differ: the child indices to the differing node
/// on each side, and the steps taken (those both sides took together).
/// `None` when the two print the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch {
    pub path_a: Vec<usize>,
    pub path_b: Vec<usize>,
    pub steps: Vec<Step>,
}

/// Find where `a` and `b` first differ ([`Mismatch`]).
pub fn first_mismatch(a: &Expr, b: &Expr) -> Option<Mismatch> {
    if render(&a.pretty()) == render(&b.pretty()) {
        return None;
    }
    let mut m = Mismatch { path_a: Vec::new(), path_b: Vec::new(), steps: Vec::new() };
    go(a, b, &mut m);
    Some(m)
}

fn go(a: &Expr, b: &Expr, m: &mut Mismatch) {
    // Transparent wrappers first: a parenthesis or a highlighting on one
    // side only is not a difference.
    if let Some(a1) = peel(a) {
        m.path_a.push(0);
        return go(a1, b, m);
    }
    if let Some(b1) = peel(b) {
        m.path_b.push(0);
        return go(a, b1, m);
    }
    let (Some((ka, ca)), Some((kb, cb))) = (shape(a), shape(b)) else { return };
    if ka.key != kb.key || ca.len() != cb.len() {
        return;
    }
    for (i, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
        if render(&x.pretty()) != render(&y.pretty()) {
            m.path_a.push(i);
            m.path_b.push(i);
            if let Some(s) = ka.steps.get(i).cloned() {
                m.steps.push(s);
            }
            return go(x, y, m);
        }
    }
}

/// The wrapper's content, for a node that only wraps one.
fn peel(e: &Expr) -> Option<&Expr> {
    match e {
        Expr::Paren(_, x) | Expr::Highlighted(_, x) | Expr::Generalized(x) => Some(x),
        _ => None,
    }
}

fn peel_mut(e: &mut Expr) -> Option<&mut Expr> {
    match e {
        Expr::Paren(_, x) | Expr::Highlighted(_, x) | Expr::Generalized(x) => Some(x),
        _ => None,
    }
}

struct Shape {
    /// Equal on both sides when the children correspond.
    key: String,
    /// The step to each child.
    steps: Vec<Step>,
}

fn spine(e: &Expr) -> (&Expr, Vec<&crate::common::NamedArg<Expr>>) {
    let mut args = Vec::new();
    let mut h = e;
    while let Expr::App(_, ap) = h {
        args.push(&ap.arg);
        h = &ap.fun;
    }
    args.reverse();
    (h, args)
}

fn hiding_key(h: Hiding) -> &'static str {
    match h {
        Hiding::NotHidden => "e",
        Hiding::Hidden => "h",
        Hiding::Instance(_) => "i",
    }
}

/// The node's children and how to compare it, if it has any.
fn shape(e: &Expr) -> Option<(Shape, Vec<&Expr>)> {
    match e {
        Expr::App(..) => {
            let (h, args) = spine(e);
            let head = render(&h.pretty());
            let mut key = format!("app{}", args.len());
            let mut steps = vec![Step::Head];
            let mut kids = vec![h];
            for (i, a) in args.iter().enumerate() {
                let name = a.thing.name.as_ref().map(|x| x.thing.thing.to_string());
                key.push_str(hiding_key(a.info.hiding));
                if let Some(x) = &name {
                    key.push_str(x);
                }
                steps.push(Step::Arg { n: i + 1, head: head.clone(), hiding: a.info.hiding, name });
                kids.push(&a.thing.thing);
            }
            Some((Shape { key, steps }, kids))
        }
        Expr::OpApp(_, d) => op_shape(&render(&d.name.pretty()), d.args.as_slice()),
        Expr::KnownOpApp(d) => op_shape(&render(&d.name.pretty()), d.args.as_slice()),
        Expr::HiddenArg(_, n) | Expr::InstanceArg(_, n) => {
            let key = format!(
                "{}{}",
                if matches!(e, Expr::HiddenArg(..)) { "h" } else { "i" },
                n.name.as_ref().map(|x| x.thing.thing.to_string()).unwrap_or_default()
            );
            Some((Shape { key, steps: vec![] }, vec![&n.thing]))
        }
        Expr::Dot(_, x) => Some((Shape { key: "dot".into(), steps: vec![] }, vec![&**x])),
        Expr::DoubleDot(_, x) => Some((Shape { key: "ddot".into(), steps: vec![] }, vec![&**x])),
        Expr::Fun(_, f) => Some((
            Shape {
                key: format!("fun{}", hiding_key(f.domain.info.hiding)),
                steps: vec![Step::Domain, Step::Codomain],
            },
            vec![&f.domain.thing, &f.codomain],
        )),
        Expr::Pi(tel, body) => {
            let mut key = "pi".to_owned();
            let mut steps = Vec::new();
            let mut kids = Vec::new();
            for (i, tb) in tel.as_slice().iter().enumerate() {
                match tb {
                    TypedBinding::TBind(_, b) => {
                        let mut names = Vec::new();
                        for x in b.binders.as_slice() {
                            key.push_str(hiding_key(x.info.hiding));
                            names.push(x.thing.thing.name.name.to_string());
                        }
                        let names = names.join(" ");
                        key.push_str(&names);
                        key.push(';');
                        steps.push(Step::BinderType { n: i + 1, names });
                        kids.push(&b.ty);
                    }
                    TypedBinding::TLet(..) => return None,
                }
            }
            steps.push(Step::Codomain);
            kids.push(&**body);
            Some((Shape { key, steps }, kids))
        }
        _ => None,
    }
}

fn op_shape<'e>(
    op: &str,
    args: &'e [crate::common::NamedArg<MaybePlaceholder<OpApp<Expr>>>],
) -> Option<(Shape, Vec<&'e Expr>)> {
    let mut kids = Vec::new();
    let mut steps = Vec::new();
    for (i, a) in args.iter().enumerate() {
        match &a.thing.thing {
            MaybePlaceholder::NoPlaceholder(_, OpApp::Ordinary(x)) => {
                kids.push(x);
                steps.push(Step::OpArg { n: i + 1, op: op.to_owned() });
            }
            _ => return None,
        }
    }
    Some((Shape { key: format!("op{}:{op}", args.len()), steps }, kids))
}

/// Child `i` of `e`, as [`shape`] (or [`peel`], for index 0 of a wrapper)
/// numbers them.
fn kid_mut(e: &mut Expr, i: usize) -> Option<&mut Expr> {
    if matches!(e, Expr::Paren(..) | Expr::Highlighted(..) | Expr::Generalized(..)) {
        return if i == 0 { peel_mut(e) } else { None };
    }
    match e {
        Expr::App(..) => {
            let n = spine(e).1.len();
            // The head is under `n` `fun`s; argument `i` under `n - i`, then
            // the argument itself.
            let down = if i == 0 { n } else { n.checked_sub(i)? };
            let mut h = e;
            for _ in 0..down {
                match h {
                    Expr::App(_, ap) => h = &mut ap.fun,
                    _ => return None,
                }
            }
            if i == 0 {
                Some(h)
            } else {
                match h {
                    Expr::App(_, ap) => Some(&mut ap.arg.thing.thing),
                    _ => None,
                }
            }
        }
        Expr::OpApp(_, d) => op_kid_mut(d.args.iter_mut().nth(i)),
        Expr::KnownOpApp(d) => op_kid_mut(d.args.iter_mut().nth(i)),
        Expr::HiddenArg(_, n) | Expr::InstanceArg(_, n) if i == 0 => Some(&mut n.thing),
        Expr::Dot(_, x) | Expr::DoubleDot(_, x) if i == 0 => Some(x),
        Expr::Fun(_, f) => match i {
            0 => Some(&mut f.domain.thing),
            1 => Some(&mut f.codomain),
            _ => None,
        },
        Expr::Pi(tel, body) => {
            let n = tel.as_slice().len();
            if i == n {
                return Some(body);
            }
            match tel.iter_mut().nth(i)? {
                TypedBinding::TBind(_, b) => Some(&mut b.ty),
                TypedBinding::TLet(..) => None,
            }
        }
        _ => None,
    }
}

fn op_kid_mut(arg: Option<&mut crate::common::NamedArg<MaybePlaceholder<OpApp<Expr>>>>) -> Option<&mut Expr> {
    match &mut arg?.thing.thing {
        MaybePlaceholder::NoPlaceholder(_, OpApp::Ordinary(x)) => Some(x),
        _ => None,
    }
}

/// `e` with the node at `path` wrapped in a [`OtherAspect::Mismatch`]
/// highlighting.  `e` unchanged if the path does not lead anywhere, or if the
/// wrapping would change the printed text.
pub fn mark(e: &Expr, path: &[usize]) -> Expr {
    let mut out = e.clone();
    let Some(node) = path.iter().try_fold(&mut out, |n, i| kid_mut(n, *i)) else {
        return e.clone();
    };
    let inner = std::mem::replace(node, Expr::Absurd(Default::default()));
    let mut asp = Aspects::default();
    asp.other_aspects.insert(OtherAspect::Mismatch);
    *node = Expr::Highlighted(Box::new(asp), Box::new(inner));
    if render(&out.pretty()) != render(&e.pretty()) {
        return e.clone();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::pretty::{render_annotated, text};
    use crate::concrete::name::QName;

    fn ident(s: &str) -> Expr {
        Expr::Ident(Box::new(QName::QName(crate::concrete::name::simple_name(s))))
    }

    fn app(f: Expr, x: Expr) -> Expr {
        Expr::App(
            Default::default(),
            Box::new(crate::concrete::App { fun: f, arg: crate::common::default_named_arg(x) }),
        )
    }

    #[test]
    fn equal_terms_have_no_mismatch() {
        let a = app(ident("f"), ident("x"));
        assert_eq!(first_mismatch(&a, &a.clone()), None);
    }

    #[test]
    fn the_first_differing_argument_is_found() {
        let a = app(app(ident("f"), ident("x")), ident("y"));
        let b = app(app(ident("f"), ident("x")), ident("z"));
        let m = first_mismatch(&a, &b).unwrap();
        assert_eq!(m.path_a, vec![2]);
        assert_eq!(m.path_b, vec![2]);
        assert_eq!(m.steps.len(), 1);
        assert_eq!(m.steps[0].phrase(), "argument 2 of f");
    }

    #[test]
    fn different_heads_mark_the_head() {
        let a = app(ident("f"), ident("x"));
        let b = app(ident("g"), ident("x"));
        let m = first_mismatch(&a, &b).unwrap();
        assert_eq!(m.path_a, vec![0]);
    }

    #[test]
    fn different_shapes_mark_the_whole() {
        let a = app(ident("f"), ident("x"));
        let b = ident("y");
        let m = first_mismatch(&a, &b).unwrap();
        assert!(m.path_a.is_empty() && m.path_b.is_empty() && m.steps.is_empty());
    }

    #[test]
    fn marking_annotates_the_subterm_and_keeps_the_text() {
        let a = app(app(ident("f"), ident("x")), Expr::Paren(Default::default(), Box::new(app(ident("g"), ident("y")))));
        let b = app(app(ident("f"), ident("x")), Expr::Paren(Default::default(), Box::new(app(ident("g"), ident("w")))));
        let m = first_mismatch(&a, &b).unwrap();
        // Into the parenthesis (a wrapper: index 0), then argument 1 of g.
        assert_eq!(m.path_a, vec![2, 0, 1]);
        let ma = mark(&a, &m.path_a);
        let (t, spans) = render_annotated(&ma.pretty());
        assert_eq!(t, "f x (g y)");
        let marked: Vec<_> = spans
            .iter()
            .filter(|(_, _, x)| x.other_aspects.contains(&OtherAspect::Mismatch))
            .map(|(s, e, _)| (*s, *e))
            .collect();
        assert_eq!(marked, vec![(7, 8)]);
        let _ = text::<Aspects>("");
    }
}
