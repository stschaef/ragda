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
                    .any(|(x, y)| x.arg_info != y.arg_info)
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
        arg_info,
        un_arg: Named { name, named_thing },
    } = p;
    Some(Arg {
        arg_info,
        un_arg: Named {
            name,
            named_thing: merge(ren, named_thing, &q.un_arg.named_thing)?,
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
                    .any(|(a, b)| a.arg_info != b.arg_info)
            {
                return None;
            }
            for (a, b) in c.args.iter().zip(view.args.into_iter()) {
                match_expr(&a.un_arg.named_thing, b.un_arg.named_thing, sub)?;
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
                    .any(|(a, b)| a.arg_info != b.arg_info)
            {
                return None;
            }
            for (a, b) in c.args.iter().zip(c2.args.into_vec().into_iter()) {
                match_pat(&a.un_arg.named_thing, b.un_arg.named_thing, sub)?;
            }
            Some(())
        }
        _ => None,
    }
}
