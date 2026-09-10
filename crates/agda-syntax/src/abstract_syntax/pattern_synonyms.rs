//! Mirrors `Agda.Syntax.Abstract.PatternSynonyms`.
//!
//! Folding pattern-synonym definitions back up for printing, and merging
//! definitions so that overloaded pattern synonyms can be handled as one.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's matcher runs in `WriterT (Map Name e) Maybe`.  Here the writer
//! is an explicit `&mut BTreeMap` accumulator and the `Maybe` is `Option`;
//! since a failed match discards the accumulator, there is no observable
//! difference.

use super::views::app_view;
use super::*;
use std::collections::BTreeMap;

/// `mergePatternSynDefs`: merge a list of pattern-synonym definitions.
///
/// Fails unless all the definitions have the same shape, i.e. are equal up to
/// renaming of variables and of constructor names.
pub fn merge_pattern_syn_defs(defs: List1<PatternSynDefn>) -> Option<PatternSynDefn> {
    let (head, tail) = defs.into_head_tail();
    tail.into_iter().try_fold(head, merge_def)
}

/// `mergeDef`.
fn merge_def(a: PatternSynDefn, b: PatternSynDefn) -> Option<PatternSynDefn> {
    // The parameter lists have to agree up to renaming.
    if a.params.len() != b.params.len()
        || a.params
            .iter()
            .zip(b.params.iter())
            .any(|(x, y)| x.hiding != y.hiding)
    {
        return None;
    }
    let ren: Vec<(Name, Name)> = a
        .params
        .iter()
        .zip(b.params.iter())
        .map(|(x, y)| (x.thing.clone(), y.thing.clone()))
        .collect();
    let pattern = merge(&ren, a.pattern, &b.pattern)?;
    Some(PatternSynDefn {
        params: a.params,
        pattern,
    })
}

fn merge(
    ren: &[(Name, Name)],
    p: Pattern<Void>,
    q: &Pattern<Void>,
) -> Option<Pattern<Void>> {
    match (p, q) {
        (Pattern::VarP(x), Pattern::VarP(y)) => {
            let ok = ren
                .iter()
                .any(|(a, b)| a == x.un_bind() && b == y.un_bind());
            ok.then_some(Pattern::VarP(x))
        }
        (Pattern::LitP(l), Pattern::LitP(l2)) => (l.literal == l2.literal).then_some(Pattern::LitP(l)),
        (Pattern::WildP(i), Pattern::WildP(_)) => Some(Pattern::WildP(i)),
        (Pattern::ConP(c), Pattern::ConP(c2)) => {
            let pat::ConP { info, name, args } = *c;
            if args.len() != c2.args.len()
                || args
                    .iter()
                    .zip(c2.args.iter())
                    .any(|(x, y)| x.info != y.info)
            {
                return None;
            }
            let mut out = Vec::with_capacity(args.len());
            for (x, y) in args.into_vec().into_iter().zip(c2.args.iter()) {
                out.push(merge_arg(ren, x, y)?);
            }
            Some(Pattern::ConP(Box::new(pat::ConP {
                info,
                name: name.merge(c2.name.clone()),
                args: out.into_boxed_slice(),
            })))
        }
        _ => None,
    }
}

fn merge_arg(
    ren: &[(Name, Name)],
    p: NamedArg<Pattern<Void>>,
    q: &NamedArg<Pattern<Void>>,
) -> Option<NamedArg<Pattern<Void>>> {
    let Arg {
        info: arg_info,
        thing: Named { name, thing: named_thing },
    } = p;
    Some(Arg {
        info: arg_info,
        thing: Named {
            name,
            thing: merge(ren, named_thing, &q.thing.thing)?,
        },
    })
}

/// `allPossibleConstructorsAppearInSynonym`: every constructor the *use* could
/// mean must also be one the *synonym* could mean.
fn all_possible_constructors_appear_in_synonym(x: &AmbiguousQName, x2: &AmbiguousQName) -> bool {
    let xs = x.get_ambiguous();
    x2.get_ambiguous().iter().all(|y| xs.iter().any(|z| z == y))
}

/// `runMatch`: turn the accumulated substitution into one value per parameter.
fn run_match<E>(
    def: &PatternSynDefn,
    sub: BTreeMap<Name, E>,
) -> Option<Vec<WithHiding<E>>>
where
    E: Clone,
{
    def.params
        .iter()
        .map(|x| {
            sub.get(&x.thing)
                .cloned()
                .map(|e| WithHiding::new(x.hiding, e))
        })
        .collect()
}

/// `matchPatternSyn`: match an expression against a pattern synonym.
pub fn match_pattern_syn(def: &PatternSynDefn, e: Expr) -> Option<Vec<WithHiding<Expr>>> {
    let mut sub = BTreeMap::new();
    match_expr(&def.pattern, e, &mut sub)?;
    run_match(def, sub)
}

fn match_expr(p: &Pattern<Void>, e: Expr, sub: &mut BTreeMap<Name, Expr>) -> Option<()> {
    match p {
        Pattern::VarP(x) => {
            sub.insert(x.un_bind().clone(), e);
            Some(())
        }
        Pattern::LitP(l) => match e {
            Expr::Lit(l2) if l.literal == l2.literal => Some(()),
            _ => None,
        },
        Pattern::ConP(c) => {
            let view = app_view(e);
            let x2 = match view.head {
                Expr::Con(x) => *x,
                _ => return None,
            };
            if !all_possible_constructors_appear_in_synonym(&c.name, &x2) {
                return None;
            }
            // Check that the hiding agrees.  (Upstream: "TODO: too strict?")
            if c.args.len() != view.args.len()
                || c.args
                    .iter()
                    .zip(view.args.iter())
                    .any(|(a, b)| a.info != b.info)
            {
                return None;
            }
            for (a, b) in c.args.iter().zip(view.args.into_iter()) {
                match_expr(&a.thing.thing, b.thing.thing, sub)?;
            }
            Some(())
        }
        _ => None,
    }
}

/// `matchPatternSynP`: match a pattern against a pattern synonym.
pub fn match_pattern_syn_p<E: Clone>(
    def: &PatternSynDefn,
    q: Pattern<E>,
) -> Option<Vec<WithHiding<Pattern<E>>>> {
    let mut sub = BTreeMap::new();
    match_pat(&def.pattern, q, &mut sub)?;
    run_match(def, sub)
}

fn match_pat<E: Clone>(
    p: &Pattern<Void>,
    q: Pattern<E>,
    sub: &mut BTreeMap<Name, Pattern<E>>,
) -> Option<()> {
    match (p, q) {
        (Pattern::VarP(x), q) => {
            sub.insert(x.un_bind().clone(), q);
            Some(())
        }
        (Pattern::LitP(l), Pattern::LitP(l2)) => (l.literal == l2.literal).then_some(()),
        (Pattern::WildP(_), Pattern::WildP(_)) => Some(()),
        (Pattern::ConP(c), Pattern::ConP(c2)) => {
            if !all_possible_constructors_appear_in_synonym(&c.name, &c2.name) {
                return None;
            }
            if c.args.len() != c2.args.len()
                || c.args
                    .iter()
                    .zip(c2.args.iter())
                    .any(|(a, b)| a.info != b.info)
            {
                return None;
            }
            for (a, b) in c.args.iter().zip(c2.args.into_vec().into_iter()) {
                match_pat(&a.thing.thing, b.thing.thing, sub)?;
            }
            Some(())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::test_support::*;
    use super::*;
    use crate::info::ConPatInfo;

    fn var_pv(s: &mut name::NameIdSupply, x: &str) -> (Name, Pattern<Void>) {
        let n = name(s, x);
        (n.clone(), Pattern::VarP(Box::new(mk_bind_name(n))))
    }

    fn con_pv(c: QName, args: Vec<Pattern<Void>>) -> Pattern<Void> {
        Pattern::ConP(Box::new(pat::ConP {
            info: ConPatInfo::default(),
            name: AmbiguousQName::unambiguous(c),
            args: args
                .into_iter()
                .map(crate::common::default_named_arg)
                .collect(),
        }))
    }

    /// The definition `pattern p x y = c x y`.
    fn defn(s: &mut name::NameIdSupply, c: QName) -> (PatternSynDefn, Name, Name) {
        let (x, px) = var_pv(s, "x");
        let (y, py) = var_pv(s, "y");
        (
            PatternSynDefn {
                params: Box::new([
                    WithHiding::pure(x.clone()),
                    WithHiding::pure(y.clone()),
                ]),
                pattern: con_pv(c, vec![px, py]),
            },
            x,
            y,
        )
    }

    #[test]
    fn match_pattern_syn_binds_the_parameters() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let (d, _, _) = defn(&mut s, c.clone());
        let a = var(&mut s, "a");
        let b = var(&mut s, "b");
        let e = Expr::Con(Box::new(AmbiguousQName::unambiguous(c)))
            .app([
                crate::common::default_named_arg(a.clone()),
                crate::common::default_named_arg(b.clone()),
            ]);
        let out = match_pattern_syn(&d, e).expect("should match");
        assert_eq!(out.len(), 2);
        assert_eq!(out[0].thing, a);
        assert_eq!(out[1].thing, b);
    }

    #[test]
    fn match_pattern_syn_rejects_a_different_constructor() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let (d, _, _) = defn(&mut s, c);
        let other = qname(&mut s, "other");
        let e = Expr::Con(Box::new(AmbiguousQName::unambiguous(other))).app([
            crate::common::default_named_arg(var(&mut s, "a")),
            crate::common::default_named_arg(var(&mut s, "b")),
        ]);
        assert!(match_pattern_syn(&d, e).is_none());
    }

    #[test]
    fn match_pattern_syn_rejects_the_wrong_arity() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let (d, _, _) = defn(&mut s, c.clone());
        let e = Expr::Con(Box::new(AmbiguousQName::unambiguous(c)))
            .app([crate::common::default_named_arg(var(&mut s, "a"))]);
        assert!(match_pattern_syn(&d, e).is_none());
    }

    #[test]
    fn match_pattern_syn_p_binds_the_parameters() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let (d, _, _) = defn(&mut s, c.clone());
        let a = var_p(&mut s, "a");
        let b = var_p(&mut s, "b");
        let q = con_p(c, vec![a.clone(), b.clone()]);
        let out = match_pattern_syn_p(&d, q).expect("should match");
        assert_eq!(out.len(), 2);
        assert_eq!(out[0].thing, a);
        assert_eq!(out[1].thing, b);
    }

    #[test]
    fn merge_pattern_syn_defs_merges_alpha_equivalent_definitions() {
        let mut s = supply();
        let c1 = qname(&mut s, "c");
        let c2 = qname(&mut s, "c'");
        let (d1, _, _) = defn(&mut s, c1.clone());
        let (d2, _, _) = defn(&mut s, c2.clone());
        let merged =
            merge_pattern_syn_defs(List1::cons(d1, vec![d2])).expect("shapes agree");
        // The constructor of the merged definition is ambiguous between the two.
        match merged.pattern {
            Pattern::ConP(p) => {
                assert!(p.name.is_ambiguous());
                assert_eq!(p.name.len(), 2);
            }
            _ => panic!("expected a ConP"),
        }
    }

    #[test]
    fn merge_pattern_syn_defs_rejects_different_shapes() {
        let mut s = supply();
        let c = qname(&mut s, "c");
        let (d1, _, _) = defn(&mut s, c.clone());
        let (x, px) = var_pv(&mut s, "x");
        let (y, _) = var_pv(&mut s, "y");
        let d2 = PatternSynDefn {
            params: Box::new([WithHiding::pure(x), WithHiding::pure(y)]),
            // `c x _` instead of `c x y`
            pattern: con_pv(
                c,
                vec![px, Pattern::WildP(Box::new(crate::info::pat_no_range()))],
            ),
        };
        assert!(merge_pattern_syn_defs(List1::cons(d1, vec![d2])).is_none());
    }
}
