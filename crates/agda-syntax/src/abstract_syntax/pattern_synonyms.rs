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

/* -------------------------------------------------------------------------- */
/* Expanding pattern synonyms                                                 */
/* -------------------------------------------------------------------------- */

/// Why [`expand_pattern_synonyms`] (or [`expand_pattern_synonym_expr`]) could
/// not expand a use of a pattern synonym.
///
/// Upstream raises each of these as a `TypeError` in `TCM`; the scope checker
/// and the type checker are separate crates here, so each caller wraps the
/// reason in its own error type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatSynError {
    /// `lookupSinglePatternSyn`'s `notInScopeError` (`Monad/State.hs:596`):
    /// the store has no definition for this name.
    NotInScope(QName),
    /// `CannotResolveAmbiguousPatternSynonym` (`Monad/State.hs:585`): the
    /// alternatives of an ambiguous use do not have the same shape.
    CannotResolveAmbiguous(AmbiguousQName),
    /// `BadArgumentsToPatternSynonym`: `insertImplicitPatSynArgs` said
    /// `Nothing` (too many arguments, or a hiding mismatch).
    BadArguments(AmbiguousQName),
    /// `TooFewArgumentsToPatternSynonym`: a pattern use left a visible
    /// parameter without an argument.
    TooFewArguments(AmbiguousQName),
}

impl PatSynError {
    /// The upstream `TypeError` constructor (`Errors/Names.hs`).
    /// `NotInScope` is `notInScopeError`'s `NotInScope`.
    pub fn error_name(&self) -> &'static str {
        match self {
            PatSynError::NotInScope(_) => "NotInScope",
            PatSynError::CannotResolveAmbiguous(_) => "CannotResolveAmbiguousPatternSynonym",
            PatSynError::BadArguments(_) => "BadArgumentsToPatternSynonym",
            PatSynError::TooFewArguments(_) => "TooFewArgumentsToPatternSynonym",
        }
    }
}

impl std::fmt::Display for PatSynError {
    /// `Pretty/Call.hs`/`Errors.hs`'s wording, minus the candidate list of
    /// the ambiguous case.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PatSynError::NotInScope(x) => write!(f, "Not in scope: {x}"),
            PatSynError::CannotResolveAmbiguous(x) => write!(
                f,
                "Cannot resolve overloaded pattern synonym {}, since candidates \
                 have different shapes",
                x.head_amb_q()
            ),
            PatSynError::BadArguments(x) => {
                write!(f, "Bad arguments to pattern synonym {}", x.head_amb_q())
            }
            PatSynError::TooFewArguments(x) => {
                write!(f, "Too few arguments to pattern synonym {}", x.head_amb_q())
            }
        }
    }
}

/// `lookupPatternSyn` (`TypeChecking/Monad/State.hs:579`).
///
/// ```haskell
/// lookupPatternSyn ambX = do
///   let xs = getAmbiguous ambX
///   defs <- traverse lookupSinglePatternSyn xs
///   case mergePatternSynDefs defs of
///     Just def   -> return def
///     Nothing    -> typeError $ CannotResolveAmbiguousPatternSynonym $ List1.zip xs defs
/// ```
///
/// `lookup` is `lookupSinglePatternSyn`: the local store first, then the
/// imported one.  The caller supplies it because the store lives in whichever
/// state the caller has (`ScopeM` or `TCState`).
pub fn lookup_pattern_syn(
    lookup: &dyn Fn(&QName) -> Option<PatternSynDefn>,
    amb: &AmbiguousQName,
) -> Result<PatternSynDefn, PatSynError> {
    let xs = amb.get_ambiguous();
    let mut defs: Vec<PatternSynDefn> = Vec::with_capacity(xs.len());
    for x in xs.iter() {
        match lookup(x) {
            Some(d) => defs.push(d),
            None => return Err(PatSynError::NotInScope(x.clone())),
        }
    }
    let defs = List1::from_vec(defs)
        .ok_or_else(|| PatSynError::NotInScope(amb.head_amb_q().clone()))?;
    merge_pattern_syn_defs(defs).ok_or_else(|| PatSynError::CannotResolveAmbiguous(amb.clone()))
}

/// A placeholder child, overwritten before anything can observe it.
fn hole<E>() -> Pattern<E> {
    Pattern::WildP(Box::new(PatInfo::default()))
}

/// Move the direct sub-patterns of `p` out, leaving [`hole`]s, in the order
/// `traverseAPatternM` visits them.
fn take_children<E>(p: &mut Pattern<E>) -> Vec<Pattern<E>> {
    fn args<E>(xs: &mut [NamedArg<Pattern<E>>], out: &mut Vec<Pattern<E>>) {
        for a in xs.iter_mut() {
            out.push(std::mem::replace(&mut a.thing.thing, hole()));
        }
    }
    let mut out = Vec::new();
    match p {
        Pattern::ConP(b) => args(&mut b.args, &mut out),
        Pattern::DefP(b) => args(&mut b.args, &mut out),
        Pattern::PatternSynP(b) => args(&mut b.args, &mut out),
        Pattern::AsP(b) => out.push(std::mem::replace(&mut b.pattern, hole())),
        Pattern::WithP(b) => out.push(std::mem::replace(&mut b.pattern, hole())),
        Pattern::RecP(b) => {
            for f in b.fields.iter_mut() {
                out.push(std::mem::replace(&mut f.expr, hole()));
            }
        }
        Pattern::VarP(_)
        | Pattern::ProjP(_)
        | Pattern::WildP(_)
        | Pattern::DotP(_)
        | Pattern::AbsurdP(_)
        | Pattern::LitP(_)
        | Pattern::EqualP(_) => {}
    }
    out
}

/// The inverse of [`take_children`]: fill the holes back in, in order.
fn put_children<E>(p: &mut Pattern<E>, kids: Vec<Pattern<E>>) {
    let mut it = kids.into_iter();
    let mut next = || it.next().unwrap_or_else(hole);
    match p {
        Pattern::ConP(b) => b.args.iter_mut().for_each(|a| a.thing.thing = next()),
        Pattern::DefP(b) => b.args.iter_mut().for_each(|a| a.thing.thing = next()),
        Pattern::PatternSynP(b) => b.args.iter_mut().for_each(|a| a.thing.thing = next()),
        Pattern::AsP(b) => b.pattern = next(),
        Pattern::WithP(b) => b.pattern = next(),
        Pattern::RecP(b) => b.fields.iter_mut().for_each(|f| f.expr = next()),
        _ => {}
    }
}

/// An iterative post-order rebuild of a pattern.
///
/// `split` turns a node of the input into the corresponding output node with
/// [`hole`]s for children, plus those children; `join` runs on the output node
/// once its children have been rebuilt and put back.  `join` therefore sees a
/// node *after* its children, left to right, which is `postTraverseAPatternM`'s
/// order.  An explicit stack rather than recursion, because the pattern is
/// user-sized.
fn rebuild_pattern<A, B, Err>(
    root: Pattern<A>,
    split: &mut dyn FnMut(Pattern<A>) -> (Pattern<B>, Vec<Pattern<A>>),
    join: &mut dyn FnMut(Pattern<B>) -> Result<Pattern<B>, Err>,
) -> Result<Pattern<B>, Err> {
    enum Work<A, B> {
        Visit(Pattern<A>),
        Build(Pattern<B>, usize),
    }
    let mut stack: Vec<Work<A, B>> = vec![Work::Visit(root)];
    let mut out: Vec<Pattern<B>> = Vec::new();
    while let Some(w) = stack.pop() {
        match w {
            Work::Visit(p) => {
                let (shell, kids) = split(p);
                stack.push(Work::Build(shell, kids.len()));
                stack.extend(kids.into_iter().rev().map(Work::Visit));
            }
            Work::Build(mut shell, n) => {
                let kids = out.split_off(out.len() - n);
                put_children(&mut shell, kids);
                out.push(join(shell)?);
            }
        }
    }
    Ok(out.pop().unwrap_or_else(hole))
}

/// `postTraverseAPatternM`, iteratively (see [`rebuild_pattern`]).
pub fn post_traverse_pattern<E, Err>(
    p: Pattern<E>,
    f: &mut dyn FnMut(Pattern<E>) -> Result<Pattern<E>, Err>,
) -> Result<Pattern<E>, Err> {
    rebuild_pattern(
        p,
        &mut |mut q| {
            let kids = take_children(&mut q);
            (q, kids)
        },
        f,
    )
}

/// `vacuous :: Pattern' Void -> Pattern' e`, iteratively.
pub fn vacuous_pattern<E>(p: Pattern<Void>) -> Pattern<E> {
    fn nap<E>(a: NamedArg<Pattern<Void>>, kids: &mut Vec<Pattern<Void>>) -> NamedArg<Pattern<E>> {
        let Arg { info, thing: Named { name, thing } } = a;
        kids.push(thing);
        Arg { info, thing: Named { name, thing: hole() } }
    }
    let r: Result<Pattern<E>, Void> = rebuild_pattern(
        p,
        &mut |q| {
            let mut kids = Vec::new();
            let shell = match q {
                Pattern::VarP(x) => Pattern::VarP(x),
                Pattern::ProjP(x) => Pattern::ProjP(x),
                Pattern::WildP(x) => Pattern::WildP(x),
                Pattern::AbsurdP(x) => Pattern::AbsurdP(x),
                Pattern::LitP(x) => Pattern::LitP(x),
                Pattern::DotP(d) => match d.expr {},
                Pattern::EqualP(e) => match e.equations.head().0 {},
                Pattern::ConP(b) => {
                    let pat::ConP { info, name, args } = *b;
                    let args = args.into_vec().into_iter().map(|a| nap(a, &mut kids)).collect();
                    Pattern::ConP(Box::new(pat::ConP { info, name, args }))
                }
                Pattern::DefP(b) => {
                    let pat::DefP { info, name, args } = *b;
                    let args = args.into_vec().into_iter().map(|a| nap(a, &mut kids)).collect();
                    Pattern::DefP(Box::new(pat::DefP { info, name, args }))
                }
                Pattern::PatternSynP(b) => {
                    let pat::PatternSynP { info, name, args } = *b;
                    let args = args.into_vec().into_iter().map(|a| nap(a, &mut kids)).collect();
                    Pattern::PatternSynP(Box::new(pat::PatternSynP { info, name, args }))
                }
                Pattern::AsP(b) => {
                    let pat::AsP { info, name, pattern } = *b;
                    kids.push(pattern);
                    Pattern::AsP(Box::new(pat::AsP { info, name, pattern: hole() }))
                }
                Pattern::WithP(b) => {
                    let pat::WithP { info, pattern } = *b;
                    kids.push(pattern);
                    Pattern::WithP(Box::new(pat::WithP { info, pattern: hole() }))
                }
                Pattern::RecP(b) => {
                    let pat::RecP { kw, info, fields } = *b;
                    let fields = fields
                        .into_vec()
                        .into_iter()
                        .map(|f| {
                            kids.push(f.expr);
                            FieldAssignment { name: f.name, expr: hole() }
                        })
                        .collect();
                    Pattern::RecP(Box::new(pat::RecP { kw, info, fields }))
                }
            };
            (shell, kids)
        },
        &mut Ok,
    );
    match r {
        Ok(p) => p,
        Err(never) => match never {},
    }
}

/// `substPattern' subE s p` for a `p` with no dot or equality patterns (a
/// pattern synonym's right-hand side), iteratively: replace each variable
/// pattern bound in `s`.  An as-variable is never substituted.
fn subst_pattern_vars<E: Clone>(s: &[(Name, Pattern<E>)], p: Pattern<E>) -> Pattern<E> {
    let r: Result<Pattern<E>, Void> = post_traverse_pattern(p, &mut |q| {
        Ok(match q {
            Pattern::VarP(ref x) => match s.iter().find(|(n, _)| n == x.un_bind()) {
                Some((_, r)) => r.clone(),
                None => q,
            },
            q => q,
        })
    });
    match r {
        Ok(p) => p,
        Err(never) => match never {},
    }
}

/// `expandPatternSynonyms'` (`TypeChecking/Patterns/Abstract.hs:66`):
/// expand away, deeply, every pattern synonym in a pattern.
///
/// ```haskell
/// expandPatternSynonyms' = postTraverseAPatternM $ \case
///   A.PatternSynP i x as -> setCurrentRange i $ do
///     A.PatternSynDefn ns p <- killRange <$> lookupPatternSyn x
///     mapM_ raiseWarningsOnUsage $ A.getAmbiguous x
///     p <- expandPatternSynonyms' (vacuous p :: A.Pattern' e)
///     case A.insertImplicitPatSynArgs (\ _h r -> A.WildP (PatRange r)) (getRange x) ns as of
///       Nothing       -> typeError $ BadArgumentsToPatternSynonym x
///       Just (_, _:_) -> typeError $ TooFewArgumentsToPatternSynonym x
///       Just (s, [])  -> do
///         let subE _ = __IMPOSSIBLE__   -- No dot patterns in p
///         return $ setRange (getRange i) $ substPattern' subE s p
///   p -> return p
/// ```
///
/// # Deviations
///
/// * `raiseWarningsOnUsage` is not run: it needs the `WARNING_ON_USAGE`
///   table, which `agda-syntax` does not have.  A warning, never a verdict,
///   unless a `-W error` turns it into one; see the callers.
pub fn expand_pattern_synonyms<E: Clone>(
    lookup: &dyn Fn(&QName) -> Option<PatternSynDefn>,
    p: Pattern<E>,
) -> Result<Pattern<E>, PatSynError> {
    expand_pattern_synonyms_at(lookup, p).map_err(|(_, e)| e)
}

/// [`expand_pattern_synonyms`], with the error's `setCurrentRange i`: the
/// range of the `PatternSynP` being expanded when it was raised, which is
/// where upstream reports it.  An error inside the stored definition (whose
/// ranges upstream has `killRange`d) is at the use's range too.
pub fn expand_pattern_synonyms_at<E: Clone>(
    lookup: &dyn Fn(&QName) -> Option<PatternSynDefn>,
    p: Pattern<E>,
) -> Result<Pattern<E>, (Range, PatSynError)> {
    post_traverse_pattern(p, &mut |q| match q {
        Pattern::PatternSynP(b) => {
            let pat::PatternSynP { info, name, args } = *b;
            let at = |e: PatSynError| (info.range(), e);
            // `killRange <$> lookupPatternSyn x`: nothing in the expansion
            // points back at the definition, so an error about a part of it
            // is reported at the enclosing range (`setCurrentRange i`, or the
            // left-hand side's).
            let def = lookup_pattern_syn(lookup, &name).map_err(at)?.kill_range();
            // "Must expand arguments before instantiating otherwise pattern
            //  synonyms could get into dot patterns (which is __IMPOSSIBLE__)."
            // The arguments were expanded first by the post-order traversal; a
            // stored definition is already expanded (`NicePatternSyn` stores
            // `ep`), so this nested call is upstream's belt-and-braces and
            // finds nothing to do.
            let body: Pattern<E> =
                expand_pattern_synonyms(lookup, vacuous_pattern(def.pattern)).map_err(at)?;
            let wild = |_h: Hiding, r: Range| Pattern::WildP(Box::new(PatInfo(r)));
            match insert_implicit_pat_syn_args(&wild, name.range(), &def.params, &args) {
                None => Err(at(PatSynError::BadArguments(name))),
                Some((_, rest)) if !rest.is_empty() => {
                    Err(at(PatSynError::TooFewArguments(name)))
                }
                Some((s, _)) => Ok(subst_pattern_vars(&s, body).set_range(info.range())),
            }
        }
        q => Ok(q),
    })
}

/// [`expand_pattern_synonyms`] over a list of named-argument patterns
/// (`instance ExpandPatternSynonyms [a]`, `(Arg a)`, `(Named n a)`).
///
/// The error comes with the range upstream raises it at
/// ([`expand_pattern_synonyms_at`]).
pub fn expand_pattern_synonyms_args<E: Clone>(
    lookup: &dyn Fn(&QName) -> Option<PatternSynDefn>,
    ps: Vec<NamedArg<Pattern<E>>>,
) -> Result<Vec<NamedArg<Pattern<E>>>, (Range, PatSynError)> {
    ps.into_iter()
        .map(|a| {
            let Arg { info, thing: Named { name, thing } } = a;
            Ok(Arg {
                info,
                thing: Named { name, thing: expand_pattern_synonyms_at(lookup, thing)? },
            })
        })
        .collect()
}

/// Does the pattern mention a pattern synonym anywhere?  The cheap test that
/// lets callers skip the rebuild in the overwhelmingly common case.
pub fn mentions_pattern_synonym<E>(p: &Pattern<E>) -> bool {
    let mut stack: Vec<&Pattern<E>> = vec![p];
    while let Some(q) = stack.pop() {
        match q {
            Pattern::PatternSynP(_) => return true,
            Pattern::ConP(b) => stack.extend(b.args.iter().map(|a| &a.thing.thing)),
            Pattern::DefP(b) => stack.extend(b.args.iter().map(|a| &a.thing.thing)),
            Pattern::AsP(b) => stack.push(&b.pattern),
            Pattern::WithP(b) => stack.push(&b.pattern),
            Pattern::RecP(b) => stack.extend(b.fields.iter().map(|f| &f.expr)),
            _ => {}
        }
    }
    false
}

/// The `A.PatternSyn n` arm of `checkApplication`
/// (`TypeChecking/Rules/Application.hs:161`), up to the `checkExpr'` it ends
/// in:
///
/// ```haskell
/// A.PatternSyn n -> do
///   A.PatternSynDefn ns p0 <- lookupPatternSyn n
///   let p = setRange (getRange n) $ killRange $ vacuous p0
///   let meta h r = A.Underscore $ A.emptyMetaInfo{ A.metaRange = r, A.metaKind = A.hidingToMetaKind h }
///   case A.insertImplicitPatSynArgs meta (getRange n) ns args of
///     Nothing      -> typeError $ BadArgumentsToPatternSynonym n
///     Just (s, ns) -> do
///       let p' = patternToExpr p
///           e' = A.lambdaLiftExpr ns (A.substExpr s p')
///       checkExpr' cmp e' t
/// ```
///
/// `def` is the result of [`lookup_pattern_syn`].  `patternToExpr` and
/// `substExpr` are fused into one iterative walk: `substExpr` only ever
/// replaces the `Var`s that `patternToExpr` made out of `VarP`s, and it does
/// not descend into what it substitutes, so substituting at the `VarP` is the
/// same thing.  `patternToExpr` keeps no range information except inside
/// identifiers, and those are what `killRange` clears: without it the
/// constructors of the expansion point at the synonym's definition, and an
/// error about them is reported there rather than at the use.
pub fn expand_pattern_synonym_expr(
    def: PatternSynDefn,
    name: &AmbiguousQName,
    args: &[NamedArg<Expr>],
) -> Result<Expr, PatSynError> {
    let meta = |h: Hiding, r: Range| {
        Expr::Underscore(Box::new(MetaInfo {
            range: r,
            kind: crate::info::hiding_to_meta_kind(h),
            ..MetaInfo::empty()
        }))
    };
    let Some((s, left)) = insert_implicit_pat_syn_args(&meta, name.range(), &def.params, args)
    else {
        return Err(PatSynError::BadArguments(name.clone()));
    };
    // `p = setRange (getRange n) $ killRange $ vacuous p0`
    // (`Rules/Application.hs:163`): the expansion is at the use.
    let p = def.pattern.kill_range().set_range(name.range());
    let body = synonym_body_to_expr(p, &s);
    Ok(lambda_lift_expr(&left, body))
}

/// `substExpr s (patternToExpr p)` for a synonym's right-hand side, without
/// recursion.  See [`expand_pattern_synonym_expr`].
fn synonym_body_to_expr(p: Pattern<Void>, s: &[(Name, Expr)]) -> Expr {
    enum Work {
        Visit(Pattern<Void>, Hiding),
        /// Apply the head to the next results, wrapping each in its shell.
        App(Expr, Vec<NamedArg<()>>),
        Rec(KwRange, Vec<c::Name>),
    }
    // Push the children (last first) and return their argument shells.
    fn shells(ps: NAPs<Void>, stack: &mut Vec<Work>) -> Vec<NamedArg<()>> {
        let mut sh = Vec::with_capacity(ps.len());
        let mut kids = Vec::with_capacity(ps.len());
        for a in ps.into_vec() {
            let Arg { info, thing: Named { name, thing } } = a;
            // `instance PatternToExpr (Arg p) (Arg e)` rebinds the ambient
            // hiding to the argument's own.
            let h = info.hiding;
            sh.push(Arg { info, thing: Named { name, thing: () } });
            kids.push((thing, h));
        }
        stack.extend(kids.into_iter().rev().map(|(q, h)| Work::Visit(q, h)));
        sh
    }
    let mut stack: Vec<Work> = vec![Work::Visit(p, Hiding::NotHidden)];
    let mut out: Vec<Expr> = Vec::new();
    while let Some(w) = stack.pop() {
        match w {
            Work::Visit(q, h) => match q {
                Pattern::VarP(x) => {
                    let x = x.into_un_bind();
                    out.push(match s.iter().find(|(n, _)| *n == x) {
                        Some((_, e)) => e.clone(),
                        None => Expr::Var(Box::new(x)),
                    });
                }
                Pattern::ConP(b) => {
                    let pat::ConP { name, args, .. } = *b;
                    let mut kids = Vec::new();
                    let sh = shells(args, &mut kids);
                    stack.push(Work::App(Expr::Con(Box::new(name)), sh));
                    stack.extend(kids);
                }
                Pattern::DefP(b) => {
                    let pat::DefP { name, args, .. } = *b;
                    let mut kids = Vec::new();
                    let sh = shells(args, &mut kids);
                    stack.push(Work::App(Expr::def(name.head_amb_q().clone()), sh));
                    stack.extend(kids);
                }
                Pattern::PatternSynP(b) => {
                    let pat::PatternSynP { name, args, .. } = *b;
                    let mut kids = Vec::new();
                    let sh = shells(args, &mut kids);
                    stack.push(Work::App(Expr::PatternSyn(Box::new(name)), sh));
                    stack.extend(kids);
                }
                Pattern::ProjP(d) => out.push(Expr::Proj(Box::new(expr::Proj {
                    origin: d.origin,
                    name: d.name,
                }))),
                Pattern::WildP(_) => out.push(Expr::Underscore(Box::new(MetaInfo::empty()))),
                Pattern::AsP(a) => stack.push(Work::Visit(a.pattern, h)),
                Pattern::WithP(w) => stack.push(Work::Visit(w.pattern, h)),
                // Agda issue #7176: an absurd pattern in instance position
                // becomes an instance meta.
                Pattern::AbsurdP(_) => out.push(Expr::Underscore(Box::new(MetaInfo::of_kind(
                    crate::info::hiding_to_meta_kind(h),
                )))),
                Pattern::LitP(l) => out.push(Expr::Lit(Box::new(expr::Lit {
                    info: expr_no_range(),
                    literal: l.literal,
                }))),
                Pattern::RecP(r) => {
                    let pat::RecP { kw, fields, .. } = *r;
                    let mut names = Vec::with_capacity(fields.len());
                    let mut kids = Vec::with_capacity(fields.len());
                    for f in fields.into_vec() {
                        names.push(f.name);
                        kids.push(f.expr);
                    }
                    stack.push(Work::Rec(kw, names));
                    stack.extend(kids.into_iter().rev().map(|q| Work::Visit(q, h)));
                }
                Pattern::DotP(d) => match d.expr {},
                Pattern::EqualP(e) => match e.equations.head().0 {},
            },
            Work::App(head, sh) => {
                let args = out.split_off(out.len() - sh.len());
                let args = sh.into_iter().zip(args).map(|(a, e)| {
                    let Arg { info, thing: Named { name, .. } } = a;
                    Arg { info, thing: Named { name, thing: e } }
                });
                out.push(head.app(args));
            }
            Work::Rec(kw, names) => {
                let es = out.split_off(out.len() - names.len());
                out.push(Expr::Rec(Box::new(expr::Rec {
                    kw,
                    info: expr_no_range(),
                    assigns: names
                        .into_iter()
                        .zip(es)
                        .map(|(name, expr)| RecordAssign::Field(FieldAssignment { name, expr }))
                        .collect(),
                })));
            }
        }
    }
    out.pop().unwrap_or_else(|| Expr::Underscore(Box::new(MetaInfo::empty())))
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
