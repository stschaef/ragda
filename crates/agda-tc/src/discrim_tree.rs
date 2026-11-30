//! `Agda.TypeChecking.DiscrimTree`: the keys of the instance table's
//! discrimination tree, and a lookup that answers what `lookupDT` answers.
//!
//! Upstream indexes the signature's instances by the shape of their head
//! types: `insertDT` turns an instance's head into a path of [`Key`]s
//! (`termPath`), `mergeDT` merges the paths into one case tree, and
//! `lookupDT` walks the tree with the goal, returning the instances whose
//! path the goal may match and a [`Blocker`]: the metas whose instantiation
//! could narrow the answer (`QueryResult`, `DiscrimTree.hs:263`).
//!
//! # Deviation from the Haskell original
//!
//! * **No merged tree.**  Each instance keeps its own path
//!   ([`crate::monad::state::Definition::instance_key`], computed where
//!   upstream calls `insertDT`), and [`lookup_path`] walks the goal against
//!   one path, i.e. against `singletonDT path`.  Lookup distributes over
//!   `mergeDT`: a `CaseDT`'s branches are merged key by key
//!   (`Map.unionWith mergeDT`), a tree casing on another variable goes to the
//!   `rest` continuation, which `match` always explores, and `QueryResult` is
//!   a monoid (set union, `unblockOnEither`).  So the union of the
//!   per-instance answers is `lookupDT`'s answer, values and blocker alike.
//!   What is lost is the sharing, i.e. speed on a class with hundreds of
//!   instances.
//! * The values select the candidates (`instance_arguments::scope_defs`,
//!   `getScopeDefs`), and the blocker decides whether the goal waits
//!   (`shouldBlockOverlap`, `InstanceArguments.hs:206`).
//! * **A module parameter in an instance head is a wildcard.**  Upstream's
//!   `insertDT (length tele)` makes a variable bound outside the instance's
//!   own telescope (a parameter of the module being checked) a `LocalK`;
//!   [`instance_path`] makes every variable `FlexK`.  That path matches every
//!   goal upstream's does (and more), so the candidates are a superset of
//!   upstream's: the extra ones are `LocalK`-mismatched, i.e. rigid
//!   variables that `checkCandidates` then fails to unify.
//! * `termKeyElims` walks the spine's type without extending the context
//!   (upstream's `addContext dom`): nothing it calls reads the context.

use crate::monad::base::{pattern_violation, TCErr, Tc, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{
    AbsKind, Blocked, Blocker, Elim, NotBlocked, QNameId, Term, TermId, Type,
};
use agda_syntax::common::Hiding;

/// `Key` (`DiscrimTree/Types.hs:20`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    /// `RigidK q arity`: a rigid symbol and the number of arguments it puts
    /// on the spine.
    Rigid(QNameId, u32),
    /// `LocalK i arity`: a local variable.
    Local(u32, u32),
    /// `PiK h`: a function type (domain, and the codomain when it is not
    /// dependent).
    Pi(Hiding),
    /// `ConstK`: a constant lambda.
    Const,
    /// `SortK`.
    Sort,
    /// `FlexK`: anything else.
    Flex,
}

impl Key {
    /// `keyArity`.
    fn arity(self) -> usize {
        match self {
            Key::Rigid(_, a) | Key::Local(_, a) => a as usize,
            Key::Pi(_) => 2,
            Key::Const => 1,
            Key::Sort | Key::Flex => 0,
        }
    }
}

/// A position of the spine: a term, or one of upstream's dummies
/// (`etaExpansionDummy`, `__DUMMY_TERM__`, `explore`'s `_pad`), which split
/// as `FlexK` with no blocker.
#[derive(Clone, Copy)]
enum Item {
    Term(TermId),
    Dummy,
}

/// `discrimTreeDepthLimit`.
const DEPTH_LIMIT: usize = 16;

/// `termKeyElims True ty args` (`DiscrimTree.hs:46`): the arguments, with a
/// dummy wherever the argument's type is an eta record or blocked.  A spine
/// longer than the type's `Pi`s is a pattern violation, which
/// [`split_term_key`] turns into `FlexK`.
fn term_key_elims_precise(tc: &mut Tc<'_>, ty: Type, args: &[TermId]) -> TCM<Vec<Item>> {
    let mut out = Vec::with_capacity(args.len());
    let mut ty = ty.term;
    for a in args {
        // `ifPiTypeB ty … (patternViolation . getBlocker)`.
        let b = crate::reduce::whnf(tc, ty)?;
        let blocker = b.blocker();
        let v = b.ignore();
        let Term::Pi(dom, cod) = tc.st.terms.view(v) else {
            return pattern_violation(blocker);
        };
        // `maybeEta <- ifBlocked (unDom dom) (\_ _ -> pure True) \_ tm ->
        // isJust <$> isEtaRecordType tm`.
        let dom_ty = tc.st.terms.dom(dom).value;
        let maybe_eta = match crate::reduce::whnf(tc, dom_ty)? {
            Blocked::Blocked(..) => true,
            Blocked::NotBlocked(_, d) => match tc.st.terms.view(d) {
                Term::MetaV(..) => true,
                Term::Def(r, _) => {
                    crate::conversion::is_eta_record(tc, r)
                        && tc.st.terms.spine(d).iter().all(|e| matches!(e, Elim::Apply(..)))
                }
                _ => false,
            },
        };
        out.push(if maybe_eta { Item::Dummy } else { Item::Term(*a) });
        ty = cod.body.term;
    }
    Ok(out)
}

/// `splitTermKey precise local tm` (`DiscrimTree.hs:115`).
fn split_term_key(
    tc: &mut Tc<'_>,
    precise: bool,
    local: u32,
    tm: Item,
) -> TCM<(Key, Vec<Item>, Blocker)> {
    let Item::Term(tm) = tm else {
        return Ok((Key::Flex, Vec::new(), Blocker::never()));
    };
    // `catchPatternErr (\b -> pure (FlexK, [], b))`.
    match split_term_key_(tc, precise, local, tm) {
        Err(TCErr::PatternErr(b)) => Ok((Key::Flex, Vec::new(), b)),
        r => r.map(|(k, args)| (k, args, Blocker::never())),
    }
}

fn split_term_key_(
    tc: &mut Tc<'_>,
    precise: bool,
    local: u32,
    tm: TermId,
) -> TCM<(Key, Vec<Item>)> {
    // `(b, tm') <- ifBlocked tm (\b _ -> patternViolation b) (\b -> fmap
    // (b,) . constructorForm)`.
    let (nb, v) = match crate::reduce::whnf(tc, tm)? {
        Blocked::Blocked(b, _) => return pattern_violation(b),
        Blocked::NotBlocked(nb, v) => (nb, v),
    };
    if let Term::MetaV(m, _) = tc.st.terms.view(v) {
        return pattern_violation(Blocker::UnblockOnMeta(m));
    }
    // A level.  Upstream's `reduce` rewrites an application of a level
    // builtin to a `Level` term (`mkPrimLevelMax`, `mkPrimLevelSuc`,
    // `mkPrimLevelZero`, `Primitive.hs`), and `Level` is `splitTermKey`'s
    // last case, `FlexK`; it is blocked when one of its atoms is
    // (`reduceB' (Max m as) = … blockAny <$> traverse reduceB' as`,
    // `Reduce.hs:514`).  This port's `whnf` leaves `_⊔_ a b` a `Def`
    // ([`crate::conversion::levels::level_view`] decodes it), which made
    // `o ⊔ ℓ ⊔ ℓp ⊔ κ` in an instance's head a chain of rigid keys, a goal
    // with a level meta there "overlap", and the search wait for a meta that
    // only the search solves (1lab `Cat.Morphism.Strong.Mono`).
    let is_level = match tc.st.terms.view(v) {
        Term::Level(_) => true,
        Term::Def(q, _) => crate::monad::builtin::builtin_level_kit(tc.st)
            .is_some_and(|k| q == k.zero_name || q == k.suc_name || q == k.max_name),
        _ => false,
    };
    if is_level {
        let lv = crate::conversion::levels::level_view(tc, v)?;
        let mut blocker: Option<Blocker> = None;
        for p in &lv.plus {
            let b = match crate::reduce::whnf(tc, p.atom)? {
                Blocked::Blocked(b, _) => Some(b),
                Blocked::NotBlocked(_, a) => match tc.st.terms.view(a) {
                    Term::MetaV(m, _) => Some(Blocker::UnblockOnMeta(m)),
                    _ => None,
                },
            };
            if let Some(b) = b {
                blocker = Some(match blocker {
                    Some(acc) => acc.either(b),
                    None => b,
                });
            }
        }
        return match blocker {
            Some(b) => pattern_violation(b),
            None => Ok((Key::Flex, Vec::new())),
        };
    }
    let v = crate::monad::builtin::constructor_form(tc, v);
    let flex = (Key::Flex, Vec::new());
    let apply_args = |es: &[Elim]| -> Option<Vec<TermId>> {
        es.iter()
            .map(|e| match e {
                Elim::Apply(_, u) => Some(*u),
                _ => None,
            })
            .collect()
    };
    match tc.st.terms.view(v) {
        Term::Def(q, _) => {
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            if nb == NotBlocked::ReallyNotBlocked {
                // `(as, _) <- splitApplyElims as`: the leading arguments.
                let args: Vec<TermId> = es
                    .iter()
                    .map_while(|e| match e {
                        Elim::Apply(_, u) => Some(*u),
                        _ => None,
                    })
                    .collect();
                let Some(d) = tc.st.def_id(q) else { return Ok(flex) };
                let (is_abstract, ty) = match crate::opacity::get_const_info(tc.st, &tc.env, d) {
                    Some(Ok(def)) => (matches!(def.the_def, Defn::AbstractDefn(_)), def.ty.get()),
                    _ => return Ok(flex),
                };
                // "treat all 'Def's headed by 'AbstractDefn' as though they
                // were flexible" (issue #7304).
                if is_abstract && precise {
                    return Ok(flex);
                }
                let items = if precise {
                    term_key_elims_precise(tc, ty, &args)?
                } else {
                    args.iter().map(|a| Item::Term(*a)).collect()
                };
                return Ok((Key::Rigid(q, items.len() as u32), items));
            }
            // "When looking up an instance, it's better to treat variables
            // and neutral definitions as rigid things regardless of their
            // spines".
            if !precise {
                return Ok((Key::Rigid(q, 0), Vec::new()));
            }
            Ok(flex)
        }
        Term::Var(i, _) if i >= local => {
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            match apply_args(&es) {
                Some(args) => {
                    let items = if precise {
                        let Some(ty) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                            return Ok(flex);
                        };
                        term_key_elims_precise(tc, ty, &args)?
                    } else {
                        args.iter().map(|a| Item::Term(*a)).collect()
                    };
                    Ok((Key::Local(i - local, items.len() as u32), items))
                }
                None if !precise => Ok((Key::Local(i - local, 0), Vec::new())),
                None => Ok(flex),
            }
        }
        Term::Con(ch, _, _) => {
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            let Some(args) = apply_args(&es) else { return Ok(flex) };
            let q = tc.st.terms.con_head(ch).name;
            let items = if precise {
                // `ty = defType <$> getConstInfo q`.
                let Some(d) = tc.st.def_id(q) else { return Ok(flex) };
                let ty = match crate::opacity::get_const_info(tc.st, &tc.env, d) {
                    Some(Ok(def)) => def.ty.get(),
                    _ => return Ok(flex),
                };
                term_key_elims_precise(tc, ty, &args)?
            } else {
                args.iter().map(|a| Item::Term(*a)).collect()
            };
            Ok((Key::Rigid(q, items.len() as u32), items))
        }
        Term::Pi(dom, cod) => {
            // A non-dependent codomain is represented accurately, a
            // dependent one is a wildcard.
            let d = tc.st.terms.dom(dom);
            let h = tc.st.terms.arg_info(d.info).hiding;
            let dom_value = d.value;
            // `ret' = case isNoAbs (unEl <$> ret) of Just b -> b; Nothing ->
            // __DUMMY_TERM__`: `isNoAbs` (`Substitute/Class.hs:108`) also
            // answers `Just` for an `Abs` whose variable does not occur,
            // strengthened.
            let ret = match no_abs_body(tc, cod.kind, cod.body.term) {
                Some(b) => Item::Term(b),
                None => Item::Dummy,
            };
            Ok((Key::Pi(h), vec![Item::Term(dom_value), ret]))
        }
        // `Lam _ body | Just b <- isNoAbs body -> ConstK`.
        Term::Lam(_, body) => match no_abs_body(tc, body.kind, body.body) {
            Some(b) => Ok((Key::Const, vec![Item::Term(b)])),
            None => Ok(flex),
        },
        Term::Sort(_) => Ok((Key::Sort, Vec::new())),
        _ => Ok(flex),
    }
}

/// `isNoAbs` (`Substitute/Class.hs:108`) on a binder's body: the body
/// itself for a `NoAbs`, the body strengthened past the binder for an `Abs`
/// whose variable does not occur, and `None` otherwise.
fn no_abs_body(tc: &mut Tc<'_>, kind: AbsKind, body: TermId) -> Option<TermId> {
    match kind {
        AbsKind::NoAbs => Some(body),
        AbsKind::Abs => {
            if crate::free::free_in(&mut tc.st.terms, 0, &body) {
                return None;
            }
            let rho = crate::substitute::strengthen_s(
                &mut tc.st.terms,
                1,
                crate::syntax_internal::SubstId::ID,
            );
            Some(crate::substitute::apply_subst_term(
                &mut tc.st.terms,
                crate::syntax_internal::Tier::Scratch,
                rho,
                body,
            ))
        }
    }
}

/// `termPath discrimTreeDepthLimit True local [] [key]` (`DiscrimTree.hs:199`),
/// which is the path `insertDT local key` files a value under.
pub fn term_path(tc: &mut Tc<'_>, local: u32, key: TermId) -> TCM<Vec<Key>> {
    let mut acc = Vec::new();
    let mut todo: std::collections::VecDeque<Item> = std::collections::VecDeque::new();
    todo.push_back(Item::Term(key));
    let mut toplevel = true;
    while acc.len() < DEPTH_LIMIT {
        let Some(tm) = todo.pop_front() else { break };
        // "We still want to ignore abstractness at the very top-level of
        // instance heads, for issue #6941".
        let (k, args, _) = if toplevel {
            crate::opacity::ignore_abstract_mode(tc, |tc| split_term_key(tc, true, local, tm))?
        } else {
            split_term_key(tc, true, local, tm)?
        };
        toplevel = false;
        acc.push(k);
        for a in args.into_iter().rev() {
            todo.push_front(a);
        }
    }
    Ok(acc)
}

/// The path of an instance of type `t`: `insertDT (length tele) hdt` under
/// `tel`, where `(tel, hdt, _) = getOutputTypeName t`
/// (`addTypedInstance'`, `InstanceArguments.hs:1158-1180`).
///
/// `length tele` is the whole context, so every variable of the head is a
/// wildcard.  That makes the path independent of how much of the instance's
/// telescope is in the context and how much is still a `Pi`, and this peels
/// every `Pi` (a registered instance has no visible one past its module
/// parameters), so one function serves a declaration, a module application's
/// copy (whose type is closed) and an imported definition.
pub fn instance_path(tc: &mut Tc<'_>, t: Type) -> TCM<Vec<Key>> {
    let mut ty = t.term;
    let hd = loop {
        let v = crate::reduce::whnf(tc, ty)?.ignore();
        match tc.st.terms.view(v) {
            Term::Pi(_, cod) => ty = cod.body.term,
            _ => break v,
        }
    };
    term_path(tc, u32::MAX, hd)
}

/// `lookupDT term (singletonDT path val)` (`DiscrimTree.hs:284`): does the
/// goal `term` reach the leaf, and the blocker of the flexible positions the
/// walk forced on the way (kept whether or not it reaches the leaf, as
/// `match` combines `blockerResult blocker` with the branches' results).
pub fn lookup_path(tc: &mut Tc<'_>, term: TermId, path: &[Key]) -> TCM<(bool, Blocker)> {
    let mut spine: Vec<Item> = vec![Item::Term(term)];
    // `singletonDT`: `go focus (FlexK:ts) = go (focus + 1) ts`, `go focus
    // (t:ts) = CaseDT focus (Map.singleton t (go focus ts)) EmptyDT`.
    let mut focus = 0usize;
    let mut toplevel = true;
    let mut blocker = Blocker::never();
    for key in path {
        if *key == Key::Flex {
            focus += 1;
            continue;
        }
        // `match toplevel ts (CaseDT i branches rest) | (sp0, t:sp1) <-
        // splitAt i ts`; the other case is upstream's `__IMPOSSIBLE__`
        // ("each branch is annotated with its arity").
        let Some(t) = spine.get(focus).copied() else {
            return Ok((false, blocker));
        };
        // `split tm | localsRigid = splitTermKey False 0 tm`.
        let (k, args, b) = if toplevel {
            crate::opacity::ignore_abstract_mode(tc, |tc| split_term_key(tc, false, 0, t))?
        } else {
            split_term_key(tc, false, 0, t)?
        };
        toplevel = false;
        if k == Key::Flex {
            // `explore`: every branch, the spine padded to the branch's
            // arity; and `blockerResult blocker`.
            blocker = blocker.either(b);
            spine.splice(focus..=focus, std::iter::repeat_n(Item::Dummy, key.arity()));
        } else if k == *key {
            spine.splice(focus..=focus, args);
        } else {
            // `visit k sp'` with no such branch.
            return Ok((false, blocker));
        }
    }
    Ok((true, blocker))
}
