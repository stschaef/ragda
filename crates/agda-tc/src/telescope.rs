//! `Agda.TypeChecking.Telescope` and `Agda.Syntax.Internal.Telescope`.
//!
//! Telescopes are the other half of the substitution machinery: every rule in
//! the checker quantifies over one, eliminates one, or flattens one.
//!
//! # Two deliberate divergences from upstream's algorithms
//!
//! Both are asymptotic, and both are the kind of divergence
//! that keeps observable behaviour identical while changing the cost.
//!
//! ## 1. Telescope elimination builds **one** substitution, not `n`
//!
//! Upstream's `piApply` iterates `absApp`:
//!
//! ```haskell
//! piApply t []                      = t
//! piApply (El _ (Pi  _ b)) (a:args) = lazyAbsApp b (unArg a) `piApply` args
//! ```
//!
//! so eliminating an `n`-entry telescope walks the residual type `n` times and
//! allocates `n` substitutions.  Threading one accumulated substitution
//! (`unArg a :# rho`) and applying it once avoids that.  A `parallelS` run is cheap to *represent*,
//! but building `n` of them is still waste; [`pi_apply`] builds one.
//!
//! With 20–40 argument telescopes routine in Cubical and the categorical
//! libraries, the difference is a factor of the telescope length on one of the
//! hottest operations in the checker.
//!
//! ## 2. Meta types are `(Telescope, Type)`, not an iterated `Pi`
//!
//! See [`Teletype`].  Quantifying a type over an `n`-entry context with
//! [`tele_pi`] produces `n` nested `Pi`s, each carrying a sort annotation, and
//! the sort of an iterated `Pi` is an iterated `PiSort` — **O(n^2)** sort
//! structure for an O(n) type.  `Teletype` keeps the quantification pending
//! instead, chiefly for metavariable types.
//!
//! Our [`Tele`] is already a flat `Vec`, so a `Teletype` is just a telescope
//! and a body and needs no separate cons-list type.

use crate::substitute::{
    apply_subst_dom, apply_subst_tele, apply_subst_type,
    binder_kind, lift_s, parallel_s, raise_s,
};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, DomId, Elim, Tele, TeleEntry, Telescope, Term, TermId, Terms, Tier,
    Type,
};

/* -------------------------------------------------------------------------- */
/* Teletype                                                                   */
/* -------------------------------------------------------------------------- */

/// A [`Type`] with pending quantification.
///
/// Identical in meaning to the iterated `Pi` you would get from
/// [`tele_pi`] — [`Teletype::force`] builds it — but it is not *built* until
/// something needs the `Pi` form, which for a metavariable's type is usually
/// never.  See the module documentation for the quadratic this avoids.
///
/// `tel` is the pending quantifiers, outermost first; `ty` is the body, valid
/// under `tel`.
#[derive(Clone, PartialEq, Debug)]
pub struct Teletype {
    pub tel: Telescope,
    pub ty: Type,
}

impl Teletype {
    /// `EmptyTt t`: a type with nothing pending.
    #[must_use]
    pub fn plain(ty: Type) -> Teletype {
        Teletype {
            tel: Tele::empty(),
            ty,
        }
    }

    /// Quantify over one more domain, outermost.
    ///
    /// O(1) amortised, and — the point — it does **not** build a `PiSort`.
    pub fn extend(&mut self, name: agda_utils::Symbol, dom: DomId) {
        self.tel.entries.insert(0, TeleEntry { name, dom });
    }

    /// Quantify over a whole telescope, outermost.
    pub fn quantify(&mut self, tel: &Telescope) {
        let mut entries = tel.entries.clone();
        entries.extend_from_slice(&self.tel.entries);
        self.tel.entries = entries;
    }

    /// Is there anything pending?
    #[must_use]
    pub fn is_plain(&self) -> bool {
        self.tel.is_empty()
    }

    /// The number of pending quantifiers.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.tel.len()
    }

    /// `unpackTeletype`: the telescope and the type under it.
    ///
    /// Free here, because that is already the representation.
    #[must_use]
    pub fn unpack(&self) -> (&Telescope, Type) {
        (&self.tel, self.ty)
    }

    /// Build the iterated `Pi`.  **This is the quadratic operation** — call it
    /// only where a real `Type` is required (printing, serialisation, handing
    /// the type to the conversion checker), never to store.
    pub fn force(&self, terms: &mut Terms, tier: Tier) -> Type {
        tele_pi(terms, tier, &self.tel, self.ty)
    }
}

/* -------------------------------------------------------------------------- */
/* Building and taking apart telescopes                                       */
/* -------------------------------------------------------------------------- */

impl Tele {
    /// `ExtendTel`: append one entry, innermost.
    pub fn extend(&mut self, name: agda_utils::Symbol, dom: DomId) {
        self.entries.push(TeleEntry { name, dom });
    }

    /// The `j`-th entry, outermost first.
    #[must_use]
    pub fn get(&self, j: usize) -> Option<&TeleEntry> {
        self.entries.get(j)
    }
}

/// `telePi`: quantify a type over a telescope.
///
/// # Cost
///
/// O(n^2) in the sort component, unavoidably: `Pi` carries a sort and the sort
/// of a `Pi` is a `PiSort` over the domain's sort and the codomain's, so `n`
/// nested `Pi`s carry `n` nested `PiSort`s and each is built over the previous.
/// That is why [`Teletype`] exists.  Use this only when a `Type` is genuinely
/// required.
pub fn tele_pi(terms: &mut Terms, tier: Tier, tel: &Telescope, body: Type) -> Type {
    let mut out = body;
    // Innermost first, so that each step quantifies over one more domain.
    for e in tel.entries.iter().rev() {
        let dom_sort = terms
            .dom(e.dom)
            .sort
            .expect("a telescope entry's domain must carry a sort");
        // `NoAbs` is decided on the exact bound, which a deferred sort's is
        // not: force it first.
        out = terms.force_ty_sort(out);
        let mut kind = binder_kind_ty(terms, out);
        // `telePi' reAbs`: `mkAbs x v | 0 `freeIn` v = Abs x v | otherwise
        // = NoAbs x (raise (-1) v)` (`Substitute/Class.hs:352`).  A body
        // with other variables loose but not this one is a `NoAbs` too,
        // strengthened; printing tells the two apart (`R A → A`, not
        // `(r : R A) → A`, for a parameterised record's projection).
        if kind == AbsKind::Abs && !crate::free::free_in(terms, 0, &out) {
            let rho = crate::substitute::strengthen_s(terms, 1, crate::syntax_internal::SubstId::ID);
            out = crate::substitute::apply_subst_type(terms, tier, rho, out);
            kind = AbsKind::NoAbs;
        }
        let cod = Abs {
            name: e.name,
            kind,
            body: out,
        };
        let cod_sort_abs = Abs {
            name: e.name,
            kind,
            body: out.sort,
        };
        let sort = terms.pi_sort(tier, e.dom, dom_sort, cod_sort_abs);
        let term = terms.pi(tier, e.dom, cod);
        out = Type { sort, term };
    }
    out
}

/// `telePi_ = telePi' id` (`Substitute.hs:1519`): "Everything will be an
/// `Abs`", so even a field the rest does not depend on keeps its name — a
/// record constructor's type is `(A : Set₁) → R`, not `Set₁ → R`
/// (`Rules/Record.hs:150`, issue 322; `test/interaction/Issue8625`).  Also
/// `instance Abstract Type` (`Substitute.hs:653`).
pub fn tele_pi_abs(terms: &mut Terms, tier: Tier, tel: &Telescope, body: Type) -> Type {
    let mut out = body;
    for e in tel.entries.iter().rev() {
        let dom_sort = terms
            .dom(e.dom)
            .sort
            .expect("a telescope entry's domain must carry a sort");
        let cod = Abs {
            name: e.name,
            kind: AbsKind::Abs,
            body: out,
        };
        let cod_sort_abs = Abs {
            name: e.name,
            kind: AbsKind::Abs,
            body: out.sort,
        };
        let sort = terms.pi_sort(tier, e.dom, dom_sort, cod_sort_abs);
        let term = terms.pi(tier, e.dom, cod);
        out = Type { sort, term };
    }
    out
}

/// `telePi` with the sort left as the body's, for the non-dependent case where
/// upstream uses `telePi_`.
pub fn tele_pi_nondep(terms: &mut Terms, tier: Tier, tel: &Telescope, body: Type) -> Type {
    let mut out = body;
    for e in tel.entries.iter().rev() {
        let cod = Abs {
            name: e.name,
            kind: AbsKind::NoAbs,
            body: out,
        };
        let term = terms.pi(tier, e.dom, cod);
        out = Type {
            sort: out.sort,
            term,
        };
    }
    out
}

/// `teleLam`: abstract a term over a telescope.
pub fn tele_lam(terms: &mut Terms, tier: Tier, tel: &Telescope, body: TermId) -> TermId {
    let mut out = body;
    for e in tel.entries.iter().rev() {
        let info = terms.dom(e.dom).info;
        let kind = binder_kind(terms, out);
        out = terms.lam(
            tier,
            info,
            Abs {
                name: e.name,
                kind,
                body: out,
            },
        );
    }
    out
}

/// `telView`: peel every leading `Pi` off a type.
///
/// Returns the telescope of domains and the residual body, which lives under
/// that telescope.
pub fn tele_view(terms: &mut Terms, t: Type) -> (Telescope, Type) {
    tele_view_up_to(terms, usize::MAX, t)
}

/// `telViewUpTo`: peel at most `n` leading `Pi`s.
///
/// # Note on `NoAbs`
///
/// A `NoAbs` codomain lives in the *outer* context, so peeling it does not
/// extend the de Bruijn index space.  The view therefore returns the telescope
/// entries it actually bound, and the caller must not assume
/// `tel.len()` equals the number of `Pi`s peeled.  [`pi_apply`] accounts for
/// this the same way.
pub fn tele_view_up_to(terms: &mut Terms, n: usize, mut t: Type) -> (Telescope, Type) {
    let mut tel = Tele::empty();
    let mut peeled = 0;
    while peeled < n {
        let Term::Pi(dom, cod) = terms.view(t.term) else {
            break;
        };
        match cod.kind {
            AbsKind::Abs => {
                tel.extend(cod.name, dom);
                t = cod.body;
            }
            AbsKind::NoAbs => {
                // The codomain does not mention the bound variable, so it is
                // already in the outer context.  Record the entry and raise the
                // body so the telescope's index space stays uniform: callers
                // (and `apply_subst_tele`) expect entry `j` to be under `j`
                // binders.
                tel.extend(cod.name, dom);
                let rho = raise_s(terms, 1);
                t = apply_subst_type(terms, Tier::of(t.term.raw()), rho, cod.body);
            }
        }
        peeled += 1;
    }
    (tel, t)
}

/// `telViewUpTo'`: [`tele_view_up_to`], but **reducing before each step**.
///
/// ```haskell
/// telViewUpTo' 0 p t = return $ TelV EmptyTel t
/// telViewUpTo' n p t = do
///   t <- reduce t
///   case unEl t of
///     Pi a b | p a -> absV a (absName b) <$> telViewUpTo' (n - 1) p (absBody b)
///     _            -> return $ TelV EmptyTel t
/// ```
///
/// The predicate `p` is `const True` at the one call site this serves
/// (`assignMeta'`'s `telViewUpToPathBoundary`), so it is not a parameter here.
///
/// # Why the reduction matters
///
/// Same reason as [`pi_apply_m`]: a meta whose type is a cubical `Partial φ A`
/// has no syntactic `Pi` at all until the arity-0 primitive unfolds, so the
/// syntactic view reports "not enough `Pi`s" and `assignMeta'` reaches its
/// `__IMPOSSIBLE__` — on a program that is perfectly well typed.
///
/// # What is still deferred
///
/// Upstream's caller uses `telViewUpToPathBoundary`, which also peels a
/// `PathP` and returns the boundary it imposes on the solution.  Peeling the
/// path *without* the boundary would drop a constraint on the solution, which
/// is the over-accepting direction, so this peels `Pi` only and stops at a
/// path — leaving the caller with the "not enough Pis" branch it already had.
pub fn tele_view_up_to_m(
    tc: &mut crate::monad::base::Tc<'_>,
    n: usize,
    mut t: Type,
) -> crate::monad::base::TCM<(Telescope, Type)> {
    let mut tel = Tele::empty();
    let mut peeled = 0;
    while peeled < n {
        // `telViewUpTo'`'s `reduce t` is `instance Reduce Type`, which runs
        // under `workOnTypes` (`Reduce.hs:451`): all reductions inside
        // `onlyReduceTypes`.
        let red = crate::reduce::whnf_type(tc, t.term)?.ignore();
        t = Type {
            sort: t.sort,
            term: red,
        };
        let Term::Pi(dom, cod) = tc.st.terms.view(t.term) else {
            break;
        };
        match cod.kind {
            AbsKind::Abs => {
                tel.extend(cod.name, dom);
                t = cod.body;
            }
            AbsKind::NoAbs => {
                tel.extend(cod.name, dom);
                let rho = raise_s(&mut tc.st.terms, 1);
                // Scratch, not `Tier::of(cod.body.term)`: a persistent body
                // can carry a *scratch* sort (a meta solved during this
                // check), and raising that into the persistent tier builds a
                // persistent node over a scratch child -- the arena's
                // "promote it first" panic, reached from
                // `eta_expand_meta_safe_at` on `Succeed/CompileTimeInlining`.
                // A scratch result may point at persistent children.
                t = apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body);
            }
        }
        peeled += 1;
    }
    Ok((tel, t))
}

/// `flattenTel`: the telescope's domains, each raised into the *full*
/// telescope's context rather than its own prefix.
///
/// Upstream — note that `loop` *starts* at `size tel`, so entry `j` is raised
/// by `n - j` and the innermost entry by 1, not 0:
///
/// ```haskell
/// flattenTel tel = loop (size tel) tel
///   where
///     loop ix EmptyTel = []
///     loop ix (ExtendTel a (Abs _ tel)) = raise ix a : loop (ix - 1) tel
///     loop ix (ExtendTel a (NoAbs _ tel)) = raise ix a : loop ix tel
/// ```
///
/// The off-by-one matters: entry `j`'s domain is stated in the context of
/// entries `0..j-1`, which has `j` variables, and the full telescope has `n`,
/// so the shift is `n - j`.  For `(A : Set) (x : A)` that is `[Set, var 1]` —
/// `x`'s type is `A`, which is variable *1* once `x` itself is bound.
///
/// # Deviation from the Haskell original
///
/// The `NoAbs` case, where upstream does not decrement, is not reproduced: a
/// `NoAbs` entry binds a variable nothing mentions, and this port's `Tele` does
/// not record the distinction (`binder_kind` is recomputed from the free-variable
/// bound).  Raising a non-dependent domain by one more than upstream would is
/// not observable, because by construction nothing in it can be pointing at the
/// variable that extra shift steps over.
pub fn flatten_tel(terms: &mut Terms, tier: Tier, tel: &Telescope) -> Vec<DomId> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        // Entry `j` lives under `j` binders; the full context has `n`.
        let k = (n - j) as u32;
        if k == 0 {
            out.push(e.dom);
        } else {
            let rho = raise_s(terms, k);
            out.push(apply_subst_dom(terms, tier, rho, e.dom));
        }
    }
    out
}

/// `getVarType i`: the type of de Bruijn variable `i` of `tel`, stated in all
/// of `tel`.
///
/// This is `flattenTel tel !! (n - 1 - i)` — variable `i` is entry `n-1-i` —
/// without building the list.  The unifier asks for one entry per `Solution`
/// attempt, and flattening an n-entry telescope allocates n substitutions and n
/// domains each time.
///
/// `None` when `i` is not a variable of `tel`.
pub fn var_type(terms: &mut Terms, tier: Tier, tel: &Telescope, i: u32) -> Option<DomId> {
    let n = tel.len();
    let j = n.checked_sub(i as usize + 1)?;
    let dom = tel.entries[j].dom;
    // `flatten_tel` raises entry `j` by `n - j`, which is `i + 1`.
    let rho = raise_s(terms, i + 1);
    Some(apply_subst_dom(terms, tier, rho, dom))
}

/// `unflattenTel`: the inverse of [`flatten_tel`].
///
/// # Deviation from the Haskell original
///
/// Upstream substitutes a `parallelS` of `__IMPOSSIBLE__` terms, which asserts
/// dynamically that entry `j` does not mention the variables `flatten_tel`
/// raised it past:
///
/// ```haskell
/// rho = parallelS (replicate (size tel + 1) (withFileAndLine impossibleTerm))
/// ```
///
/// We use `strengthenS`, which says the same thing directly, and the cached
/// free-variable bound turns the assertion into a compare: a domain whose
/// bound is already low enough is returned untouched with no traversal at all.
#[track_caller]
pub fn unflatten_tel(
    terms: &mut Terms,
    tier: Tier,
    names: &[agda_utils::Symbol],
    doms: &[DomId],
) -> Telescope {
    assert_eq!(
        names.len(),
        doms.len(),
        "unflattenTel: {} names for {} domains",
        names.len(),
        doms.len()
    );
    let n = doms.len();
    let mut entries = Vec::with_capacity(n);
    for (j, (&name, &dom)) in names.iter().zip(doms).enumerate() {
        // `flatten_tel` raised entry `j` by `n - j`; undo that.  Upstream's
        // `unflattenTel' (size tel)` counts down the same way.
        let k = (n - j) as u32;
        let dom = if k == 0 {
            dom
        } else {
            let rho = crate::substitute::strengthen_s(terms, k, crate::substitute::id_s());
            apply_subst_dom(terms, tier, rho, dom)
        };
        entries.push(TeleEntry { name, dom });
    }
    Tele { entries }
}

/// `raise n` on a telescope.
pub fn raise_tele(terms: &mut Terms, tier: Tier, n: u32, tel: &Telescope) -> Telescope {
    if n == 0 {
        return tel.clone();
    }
    let rho = raise_s(terms, n);
    apply_subst_tele(terms, tier, rho, tel)
}

/// `teleArgs` / `teleVars`: the telescope's own variables, as a spine.
///
/// Entry `j` of an `n`-entry telescope is variable `n - j - 1` from inside.
pub fn tele_args(terms: &mut Terms, tier: Tier, tel: &Telescope) -> Vec<Elim> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfoId = terms.dom(e.dom).info;
        let v = terms.var(tier, (n - j - 1) as u32, &[]);
        out.push(Elim::Apply(info, v));
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Elimination                                                                */
/* -------------------------------------------------------------------------- */

/// `piApply`: eliminate a `Pi`-type by a list of arguments.
///
/// # Deviation from the Haskell original
///
/// **One substitution, not `n`.**  Upstream iterates `absApp`, walking the
/// residual type once per argument; this collects the binders first, builds a
/// single [`parallel_s`] run, and applies it once.  See the module
/// documentation.
///
/// Returns `None` if the type does not have enough `Pi`s, which is a type
/// error the caller reports rather than an internal one.
pub fn pi_apply(terms: &mut Terms, tier: Tier, t: Type, args: &[TermId]) -> Option<Type> {
    if args.is_empty() {
        return Some(t);
    }
    // Walk the `Pi` chain, recording one substitution entry per *binding*
    // binder.  A `NoAbs` codomain binds nothing and so contributes no entry:
    // that is what makes this correct in the presence of non-dependent
    // function types, which upstream gets for free by never building a bulk
    // substitution at all.
    let mut body = t;
    let mut bound: Vec<TermId> = Vec::with_capacity(args.len());
    for &a in args {
        let Term::Pi(_, cod) = terms.view(body.term) else {
            return None;
        };
        match cod.kind {
            AbsKind::Abs => {
                bound.push(a);
                body = cod.body;
            }
            AbsKind::NoAbs => {
                body = cod.body;
            }
        }
    }
    if bound.is_empty() {
        return Some(body);
    }
    // The body lives in a context extended by `bound.len()` binders, with the
    // *last* recorded one at de Bruijn index 0, so the substitution list is the
    // recorded arguments reversed.
    bound.reverse();
    let rho = parallel_s(terms, &bound);
    Some(apply_subst_type(terms, tier, rho, body))
}

/// `piApplyM'`: [`pi_apply`], but **reducing between arguments**, and taking a
/// `PathP` where a `Pi` is expected.
///
/// ```haskell
/// instance PiApplyM Term where
///   piApplyM' err t v = ifNotPiOrPathType t (\_ -> absurd <$> err) $ \ _ b ->
///                         return $ absApp b v
/// instance PiApplyM a => PiApplyM [a] where
///   piApplyM' err t = foldl' (\ mt v -> mt >>= \t -> piApplyM' err t v) (return t)
/// ```
///
/// `Ok(None)` is upstream's `err`, which every caller turns into a
/// `patternViolation` rather than a type error.
///
/// # Why the reduction is load-bearing, and not an optimisation to skip
///
/// [`pi_apply`] walks the `Pi` chain of the type *as written*.  A cubical
/// `Partial φ A` is a `Def`, not a `Pi`, until the arity-0 primitive behind it
/// unfolds — so `pi_apply` on it simply fails.  `assign`'s `checkSolutionSort`
/// is the caller where that mattered: the type of the meta `_A` inserted by
/// `{-# BUILTIN ISONEEMPTY isOneEmpty #-}` is `Partial i0 (Set _l)`, applying
/// it to the `IsOne i0` proof is how `Set _l` — and therefore `_l` itself —
/// ever gets compared to anything, and failing to apply it left `_l` open and
/// the whole conversion postponed on it forever.  That one pragma was the hole
/// that made every `--cubical` file fail in its import cone.
///
/// The loop is over an argument list the caller supplies, so it is a loop,
/// and it reduces one step of the
/// *type* per argument rather than normalising the whole thing.
pub fn pi_apply_m(
    tc: &mut crate::monad::base::Tc<'_>,
    t: Type,
    args: &[TermId],
) -> crate::monad::base::TCM<Option<Type>> {
    use crate::monad::builtin::PathView;
    let mut t = t;
    let mut i = 0;
    while i < args.len() {
        // A run of arguments over a `Pi` chain *as written* is applied in one
        // parallel substitution ([`pi_apply`]).  That is the same type the
        // one-at-a-time fold builds: the reduction it does between arguments
        // is the identity on a `Pi` (an inert head), and a substitution
        // instance of a `Pi` is a `Pi`, so the fold would take the `Pi` branch
        // at every step of the run.  What the fold costs and this does not is
        // the intermediate codomains, each a full copy of the rest of the
        // type: quadratic in the length of a meta's context, which is what
        // `checkSolutionSort` applies here.  Upstream's `absApp` is lazy and
        // never builds them either.
        let mut run = 0;
        let mut body = t;
        while i + run < args.len() {
            let Term::Pi(_, cod) = tc.st.terms.view(body.term) else {
                break;
            };
            body = cod.body;
            run += 1;
        }
        if run > 0 {
            t = pi_apply(&mut tc.st.terms, Tier::Scratch, t, &args[i..i + run])
                .expect("pi_apply over a Pi chain at least that long");
            i += run;
            continue;
        }
        let v = args[i];
        i += 1;
        // `ifPiType t yes no` reduces before it looks.
        let red = crate::reduce::reduce(tc, t.term)?;
        let t_red = Type {
            sort: t.sort,
            term: red,
        };
        if matches!(tc.st.terms.view(red), Term::Pi(..)) {
            let Some(next) = pi_apply(&mut tc.st.terms, Tier::Scratch, t_red, &[v]) else {
                return Ok(None);
            };
            t = next;
            continue;
        }
        // `pathViewAsPi'whnf`: `PathP A x y` read as `(i : I) → A i`, so
        // `absApp` of its codomain at `v` is `A v` at the path's own sort.
        let PathView::PathType { sort, ty, .. } = crate::monad::builtin::path_view(tc, t_red)
        else {
            return Ok(None);
        };
        let info = tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        let term =
            crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, ty.1, &[Elim::Apply(info, v)]);
        t = Type { sort, term };
    }
    Ok(Some(t))
}

/// [`pi_apply`] at a term-valued body, for `Defn`-level application.
pub fn pi_apply_term(
    terms: &mut Terms,
    tier: Tier,
    t: Type,
    args: &[TermId],
) -> Option<TermId> {
    pi_apply(terms, tier, t, args).map(|x| x.term)
}

/// `teleApply`/`applySubst (parallelS args)`: instantiate a telescope-bound
/// thing by arguments for its *outermost* `args.len()` entries.
///
/// One substitution, for the same reason as [`pi_apply`].
pub fn tele_apply_tele(
    terms: &mut Terms,
    tier: Tier,
    tel: &Telescope,
    args: &[TermId],
) -> Telescope {
    if args.is_empty() {
        return tel.clone();
    }
    assert!(
        args.len() <= tel.len(),
        "teleApply: {} arguments for a {}-entry telescope",
        args.len(),
        tel.len()
    );
    let mut vs: Vec<TermId> = args.to_vec();
    vs.reverse();
    let rho = parallel_s(terms, &vs);
    let rest = Tele {
        entries: tel.entries[args.len()..].to_vec(),
    };
    apply_subst_tele(terms, tier, rho, &rest)
}

/// `abstract`: put a telescope in front of something, raising it so that it
/// lives under the telescope.
pub fn abstract_tele<A>(
    terms: &mut Terms,
    tier: Tier,
    tel: &Telescope,
    x: A,
    f: impl FnOnce(&mut Terms, Tier, crate::syntax_internal::SubstId, A) -> A,
) -> A {
    if tel.is_empty() {
        return x;
    }
    let rho = raise_s(terms, tel.len() as u32);
    f(terms, tier, rho, x)
}

/// The [`AbsKind`] for a codomain, decided in O(1) from the cached bound.
fn binder_kind_ty(terms: &Terms, t: Type) -> AbsKind {
    if terms.loose_ty(t) == 0 {
        AbsKind::NoAbs
    } else {
        AbsKind::Abs
    }
}

/// Used by [`tele_pi`]'s sort component and by the sort rules.
pub fn lift_under(terms: &mut Terms, n: u32, rho: crate::syntax_internal::SubstId) -> crate::syntax_internal::SubstId {
    lift_s(terms, n, rho)
}

/* -------------------------------------------------------------------------- */
/* Dependency analysis                                                        */
/* -------------------------------------------------------------------------- */

/// `varDependencies`: close a set of de Bruijn indices under "the type of this
/// entry mentions that one".
///
/// A variable depends on *itself*, as upstream's comment says, and
/// dependencies outside the telescope are dropped.  `addLocks` is ported too:
/// a lock variable to the left of the rightmost dependency is pulled in, so a
/// tick or lock cannot be reordered past the thing it guards.
///
/// Iterative — the worklist is explicit, because the dependency chain is as
/// long as the telescope and telescopes are user-sized.
pub fn var_dependencies(
    terms: &mut Terms,
    tel: &Telescope,
    vs: &std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<u32> {
    let n = tel.len();
    let flat = flatten_tel(terms, Tier::Scratch, tel);
    let mut deps: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut work: Vec<u32> = vs.iter().copied().collect();
    while let Some(ix) = work.pop() {
        // "Ignore all deps outside the telescope."
        if ix as usize >= n {
            continue;
        }
        if !deps.insert(ix) {
            continue;
        }
        let d = flat[n - 1 - ix as usize];
        for (x, _) in crate::free::free_var_map(terms, &d).iter() {
            work.push(*x);
        }
    }
    add_locks(terms, tel, deps)
}

/// `addLocks`, the second half of `varDependencies`.
fn add_locks(
    terms: &Terms,
    tel: &Telescope,
    mut s: std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<u32> {
    // `VarSet.lookupMin`: the rightmost (innermost) variable of the set.
    let Some(&m) = s.iter().next() else {
        return s;
    };
    let n = tel.len();
    let mut locks = Vec::new();
    for (j, e) in tel.entries.iter().enumerate() {
        let lock = agda_syntax::common::LensLock::get_lock(terms.arg_info(terms.dom(e.dom).info));
        if matches!(lock, agda_syntax::common::Lock::IsLock(_)) {
            let i = (n - j - 1) as u32;
            // `takeWhile (>= m)` over `teleArgs`, which is descending.
            if i >= m {
                locks.push(i);
            }
        }
    }
    s.extend(locks);
    s
}

/// `varDependents`: the variables of the telescope whose *type* mentions one of
/// the given ones, transitively.
///
/// Unlike [`var_dependencies`], a variable does **not** depend on itself.
pub fn var_dependents(
    terms: &mut Terms,
    tel: &Telescope,
    vs: &std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<u32> {
    let n = tel.len();
    let flat = flatten_tel(terms, Tier::Scratch, tel);
    let mut deps: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut work: std::collections::BTreeSet<u32> = vs.clone();
    // Forwards through the telescope: entry `p` is variable `n - 1 - p`, and an
    // entry can only mention entries to its left, so one pass suffices.
    for (p, d) in flat.iter().enumerate() {
        let ix = (n - 1 - p) as u32;
        if crate::free::any_free_var(terms, |x| work.contains(&x), d) {
            deps.insert(ix);
            work.insert(ix);
        }
    }
    deps
}

/* -------------------------------------------------------------------------- */
/* Renamings from permutations                                                */
/* -------------------------------------------------------------------------- */

/// `renaming`: the substitution a permutation of de Bruijn *indices* induces.
///
/// ```haskell
/// renaming err p = prependS err (inversePermute p deBruijnVar) (raiseS (size p))
/// ```
///
/// If `permute p : [a]Γ -> [a]Δ` then `applySubst (renaming p) : Term Γ -> Term Δ`.
///
/// # Deviation from the Haskell original
///
/// `prependS` is a `foldr`; here it is a reverse loop that coalesces a run of
/// `Nothing`s into one `Strengthen`, which is exactly what upstream's `str n`
/// does.  The `Impossible` witness upstream threads through `Strengthen`
/// becomes this port's plain `Strengthen`, whose lookup already raises
/// [`crate::monad::base::impossible`] when a strengthened variable is reached.
pub fn renaming(terms: &mut Terms, p: &agda_utils::Permutation) -> crate::syntax_internal::SubstId {
    let gamma = p.inverse_permute_fn(|i| i);
    let mut acc = raise_s(terms, p.size() as u32);
    let mut run: u32 = 0;
    for slot in gamma.iter().copied().rev() {
        match slot {
            None => run += 1,
            Some(i) => {
                if run > 0 {
                    acc = crate::substitute::strengthen_s(terms, run, acc);
                    run = 0;
                }
                let u = terms.var(Tier::Scratch, i as u32, &[]);
                acc = crate::substitute::cons_s(terms, u, acc);
            }
        }
    }
    if run > 0 {
        acc = crate::substitute::strengthen_s(terms, run, acc);
    }
    acc
}

/// `renamingR` (`Substitute.hs:838`): if `permute π : [a]Γ -> [a]Δ` then
/// `applySubst (renamingR π) : Term Δ -> Term Γ`; π works on de Bruijn
/// *levels*.
///
/// ```haskell
/// renamingR p@(Perm n is) = xs ++# raiseS n
///   where xs = map' (\i -> deBruijnVar (n - 1 - i)) (reverse is)
/// ```
pub fn renaming_r(
    terms: &mut Terms,
    tier: Tier,
    p: &agda_utils::Permutation,
) -> crate::syntax_internal::SubstId {
    let n = p.range();
    let mut acc = raise_s(terms, n as u32);
    // `xs ++# rho` puts `xs`' first element at index 0, so cons the last
    // first; `xs` is `reverse is` mapped, so its last element is `is`' first.
    for &i in p.picks() {
        let u = terms.var(tier, (n - 1 - i) as u32, &[]);
        acc = crate::substitute::cons_s(terms, u, acc);
    }
    acc
}

/// Re-exported for the sort rules.
pub use crate::substitute::apply_subst_sort as subst_sort;
/// Re-exported for the sort rules.
pub use crate::substitute::apply_subst_term as subst_term;

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::default_arg_info;
    use agda_utils::Symbol;

    struct Fix {
        t: Terms,
        info: ArgInfoId,
        set0: crate::syntax_internal::SortId,
        ty: Type,
    }

    fn fix() -> Fix {
        let mut t = Terms::new();
        let info = t.intern_arg_info(default_arg_info());
        let l = t.closed_level(Tier::Persistent, 0);
        let set0 = t.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
        let term = t.sort_term(Tier::Persistent, set0);
        let ty = Type { sort: set0, term };
        Fix { t, info, set0, ty }
    }

    fn sym(i: u32) -> Symbol {
        Symbol::from_index(i)
    }

    impl Fix {
        /// A domain whose payload is the given term, at sort `Set 0`.
        fn dom(&mut self, tier: Tier, value: TermId) -> DomId {
            let d = crate::syntax_internal::Dom {
                info: self.info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(self.set0),
                value,
            };
            self.t.alloc_dom(tier, d)
        }

        /// A telescope whose entry `j` has the type `doms[j]`, stated in the
        /// context of entries `0..j-1` (i.e. the un-flattened convention).
        fn tele(&mut self, doms: &[TermId]) -> Telescope {
            Tele {
                entries: doms
                    .iter()
                    .enumerate()
                    .map(|(j, &u)| TeleEntry {
                        name: sym(j as u32),
                        dom: self.dom(Tier::Persistent, u),
                    })
                    .collect(),
            }
        }
    }

    fn set<const N: usize>(xs: [u32; N]) -> std::collections::BTreeSet<u32> {
        xs.into_iter().collect()
    }

    /// `varDependencies` is reflexive and transitive, and stops at the edge of
    /// the telescope.
    #[test]
    fn var_dependencies_is_the_reflexive_transitive_closure() {
        let mut f = fix();
        // Γ = (a : Set) (b : a) (c : b) (d : Set)
        //     indices        3      2      1      0
        let v0 = f.t.var(Tier::Persistent, 0, &[]);
        let s = f.ty.term;
        let tel = f.tele(&[s, v0, v0, s]);
        // `d` depends on nothing but itself.
        assert_eq!(var_dependencies(&mut f.t, &tel, &set([0])), set([0]));
        // `c`'s type is `b`, whose type is `a`.
        assert_eq!(var_dependencies(&mut f.t, &tel, &set([1])), set([1, 2, 3]));
        // A variable past the end of the telescope is ignored.
        assert_eq!(var_dependencies(&mut f.t, &tel, &set([9])), set([]));
    }

    /// `varDependents` is transitive and, unlike `varDependencies`, is *not*
    /// reflexive.  `instantiate_telescope` relies on the transitivity: it moves
    /// the dependents of the solved variable to the right, and if a dependent's
    /// own dependents were left behind the reordering would break them.
    #[test]
    fn var_dependents_is_transitive_and_not_reflexive() {
        let mut f = fix();
        let v0 = f.t.var(Tier::Persistent, 0, &[]);
        let s = f.ty.term;
        // Γ = (a : Set) (b : a) (c : b) (d : Set)
        let tel = f.tele(&[s, v0, v0, s]);
        // `a` is variable 3; `b` (2) mentions it and `c` (1) mentions `b`.
        assert_eq!(var_dependents(&mut f.t, &tel, &set([3])), set([1, 2]));
        assert_eq!(var_dependents(&mut f.t, &tel, &set([0])), set([]));
    }

    /// `renaming p` sends the old de Bruijn index `i` to the position of `i`
    /// in `p`'s picks, and strengthens away an index `p` drops.
    #[test]
    fn renaming_maps_an_index_to_its_position() {
        let mut f = fix();
        // `is = [2, 0]` over a range of 3: old 2 becomes new 0, old 0 becomes
        // new 1, and old 1 is dropped.
        let p = agda_utils::Permutation::new(3, vec![2, 0]);
        let rho = renaming(&mut f.t, &p);
        let got = |f: &mut Fix, i: u32| {
            let v = crate::substitute::lookup(&mut f.t, Tier::Scratch, rho, i);
            match f.t.term(v) {
                Term::Var(k, _) => k,
                _ => panic!("a renaming must produce variables"),
            }
        };
        assert_eq!(got(&mut f, 0), 1);
        assert_eq!(got(&mut f, 2), 0);
        // Past the range, `raiseS (size p)` takes over: index 3 is the first
        // variable outside, and there are 2 picks, so it lands at 2.
        assert_eq!(got(&mut f, 3), 2);
    }

    #[test]
    fn teletype_defers_the_quadratic_pi_sort() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        let mut tt = Teletype::plain(f.ty);
        let before = f.t.node_counts().0;
        for k in 0..20 {
            tt.extend(sym(k), d);
        }
        assert_eq!(tt.arity(), 20);
        assert_eq!(
            f.t.node_counts().0,
            before,
            "quantifying a Teletype must allocate no nodes at all"
        );
        // Forcing it builds the Pi chain, and *that* is where the PiSorts come
        // from — 20 Pi nodes plus 20 PiSort nodes.
        let forced = tt.force(&mut f.t, Tier::Persistent);
        assert!(f.t.node_counts().0 > before + 20);
        // and it really is the iterated Pi.
        let (tel, body) = tele_view(&mut f.t, forced);
        assert_eq!(tel.len(), 20);
        assert_eq!(body.term, f.ty.term);
    }

    #[test]
    fn tele_pi_and_tele_view_are_inverse() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        let tel = Tele {
            entries: (0..5)
                .map(|k| TeleEntry {
                    name: sym(k),
                    dom: d,
                })
                .collect(),
        };
        let quantified = tele_pi(&mut f.t, Tier::Persistent, &tel, f.ty);
        let (back, body) = tele_view(&mut f.t, quantified);
        assert_eq!(back.len(), 5);
        assert_eq!(body.term, f.ty.term);
    }

    /// The headline divergence: eliminating an n-entry telescope must build
    /// **one** substitution.
    #[test]
    fn pi_apply_builds_one_substitution() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        // A 10-ary dependent function type whose body mentions every binder.
        let tel = Tele {
            entries: (0..10)
                .map(|k| TeleEntry {
                    name: sym(k),
                    dom: d,
                })
                .collect(),
        };
        // Body = Var 0 ... Var 9 applied to a Def, so it is genuinely dependent
        // on all ten.
        let spine: Vec<Elim> = (0..10u32)
            .map(|k| {
                let v = f.t.var(Tier::Persistent, k, &[]);
                Elim::Apply(f.info, v)
            })
            .collect();
        let body_term = f
            .t
            .def(Tier::Persistent, crate::syntax_internal::QNameId(1), &spine);
        let body = Type {
            sort: f.set0,
            term: body_term,
        };
        let fun = tele_pi(&mut f.t, Tier::Persistent, &tel, body);

        let args: Vec<TermId> = (100..110)
            .map(|k| f.t.var(Tier::Scratch, k, &[]))
            .collect();

        let substs_before = f.t.subst_count();
        let out = pi_apply(&mut f.t, Tier::Scratch, fun, &args).expect("enough Pis");
        let substs_after = f.t.subst_count();
        assert!(
            substs_after - substs_before <= 2,
            "piApply allocated {} substitution nodes for 10 arguments; \
             it must build one parallel substitution, not one per argument",
            substs_after - substs_before
        );

        // And it must be *right*: argument k lands at the binder it belongs to.
        // The body applies Var 0 .. Var 9, where Var 0 is the innermost binder
        // (the last argument) and Var 9 the outermost (the first).
        let es = f.t.spine(out.term).to_vec();
        assert_eq!(es.len(), 10);
        for (k, e) in es.iter().enumerate() {
            let got = e.is_apply().expect("an Apply");
            let expect = args[9 - k];
            assert_eq!(
                got, expect,
                "argument at spine position {k} is wrong: piApply mis-ordered the run"
            );
        }
    }

    /// The same answer as upstream's iterated `absApp`, checked against a
    /// literal transcription of it.
    #[test]
    fn pi_apply_agrees_with_iterated_abs_app() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        let tel = Tele {
            entries: (0..4)
                .map(|k| TeleEntry {
                    name: sym(k),
                    dom: d,
                })
                .collect(),
        };
        let spine: Vec<Elim> = (0..4u32)
            .map(|k| {
                let v = f.t.var(Tier::Persistent, k, &[]);
                Elim::Apply(f.info, v)
            })
            .collect();
        let body_term = f
            .t
            .def(Tier::Persistent, crate::syntax_internal::QNameId(2), &spine);
        let body = Type {
            sort: f.set0,
            term: body_term,
        };
        let fun = tele_pi(&mut f.t, Tier::Persistent, &tel, body);
        let args: Vec<TermId> = (50..54).map(|k| f.t.var(Tier::Scratch, k, &[])).collect();

        // Upstream: piApply t (a:as) = lazyAbsApp b (unArg a) `piApply` as
        let mut iterated = fun;
        for &a in &args {
            let Term::Pi(_, cod) = f.t.term(iterated.term) else {
                panic!("expected a Pi")
            };
            iterated = crate::substitute::abs_app_ty(&mut f.t, Tier::Scratch, cod, a);
        }
        let bulk = pi_apply(&mut f.t, Tier::Scratch, fun, &args).unwrap();

        let l = f.t.promote(iterated.term);
        let r = f.t.promote(bulk.term);
        assert_eq!(
            l.get(),
            r.get(),
            "the bulk substitution disagreed with iterated absApp"
        );
    }

    /// A `NoAbs` codomain binds nothing, so it must not consume a slot in the
    /// bulk substitution.  Getting this wrong shifts every later argument by
    /// one and is exactly the kind of silent wrongness the bulk form risks.
    #[test]
    fn pi_apply_handles_non_dependent_binders() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        // A -> (x : B) -> x       (the first binder is non-dependent)
        let v0 = f.t.var(Tier::Persistent, 0, &[]);
        let inner_body = Type {
            sort: f.set0,
            term: v0,
        };
        let inner = f.t.pi(
            Tier::Persistent,
            d,
            Abs {
                name: sym(1),
                kind: AbsKind::Abs,
                body: inner_body,
            },
        );
        let inner_sort = f.t.pi_sort(
            Tier::Persistent,
            d,
            f.set0,
            Abs {
                name: sym(1),
                kind: AbsKind::Abs,
                body: f.set0,
            },
        );
        let inner_ty = Type {
            sort: inner_sort,
            term: inner,
        };
        let outer = f.t.pi(
            Tier::Persistent,
            d,
            Abs {
                name: sym(0),
                kind: AbsKind::NoAbs,
                body: inner_ty,
            },
        );
        let fun = Type {
            sort: inner_sort,
            term: outer,
        };

        let a = f.t.var(Tier::Scratch, 70, &[]);
        let b = f.t.var(Tier::Scratch, 71, &[]);
        let out = pi_apply(&mut f.t, Tier::Scratch, fun, &[a, b]).unwrap();
        assert_eq!(
            out.term, b,
            "the second argument must land at the only binding binder"
        );
    }

    #[test]
    fn pi_apply_reports_too_few_pis() {
        let mut f = fix();
        let a = f.t.var(Tier::Scratch, 0, &[]);
        assert!(
            pi_apply(&mut f.t, Tier::Scratch, f.ty, &[a]).is_none(),
            "applying a non-function must be reportable, not an internal error"
        );
    }

    #[test]
    fn pi_apply_of_nothing_is_the_identity() {
        let mut f = fix();
        let before = f.t.node_counts().0;
        assert_eq!(
            pi_apply(&mut f.t, Tier::Scratch, f.ty, &[]),
            Some(f.ty)
        );
        assert_eq!(f.t.node_counts().0, before);
    }

    #[test]
    fn tele_args_numbers_from_the_inside() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        let tel = Tele {
            entries: (0..3)
                .map(|k| TeleEntry {
                    name: sym(k),
                    dom: d,
                })
                .collect(),
        };
        let es = tele_args(&mut f.t, Tier::Persistent, &tel);
        let idxs: Vec<u32> = es
            .iter()
            .map(|e| match f.t.term(e.is_apply().unwrap()) {
                Term::Var(i, _) => i,
                other => panic!("expected Var, got {other:?}"),
            })
            .collect();
        assert_eq!(
            idxs,
            vec![2, 1, 0],
            "the outermost entry is the highest index"
        );
    }

    #[test]
    fn tele_lam_abstracts_in_order() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        let tel = Tele {
            entries: (0..3)
                .map(|k| TeleEntry {
                    name: sym(k),
                    dom: d,
                })
                .collect(),
        };
        let v2 = f.t.var(Tier::Persistent, 2, &[]);
        let l = tele_lam(&mut f.t, Tier::Persistent, &tel, v2);
        // Three nested lambdas, and the body is variable 2 — the outermost.
        let mut cur = l;
        for _ in 0..3 {
            match f.t.term(cur) {
                Term::Lam(_, b) => cur = b.body,
                other => panic!("expected Lam, got {other:?}"),
            }
        }
        assert_eq!(cur, v2);
        assert!(f.t.is_closed(l), "all three variables were bound");
    }

    #[test]
    fn flatten_tel_raises_into_the_full_context() {
        let mut f = fix();
        // Two entries, the second mentioning variable 0 (the first entry's).
        let v0 = f.t.var(Tier::Persistent, 0, &[]);
        let d0 = f.dom(Tier::Persistent, f.ty.term);
        let d1 = f.dom(Tier::Persistent, v0);
        let tel = Tele {
            entries: vec![
                TeleEntry {
                    name: sym(0),
                    dom: d0,
                },
                TeleEntry {
                    name: sym(1),
                    dom: d1,
                },
            ],
        };
        let flat = flatten_tel(&mut f.t, Tier::Persistent, &tel);
        assert_eq!(flat.len(), 2);
        // Entry 0 was raised by 2 (it is closed, so unchanged).
        assert_eq!(flat[0], d0);
        // Entry 1 by 1: `x : A` becomes `x : var 1`, because `A` is variable 1
        // once `x` itself is bound.  Raising by 0 — which this did until the
        // `Solution` step needed `flattenTel` to mean what upstream means —
        // would say `x : x`.
        let v1 = f.t.var(Tier::Persistent, 1, &[]);
        assert_eq!(f.t.dom(flat[1]).value, v1);
        assert_ne!(flat[1], d1);
        // And `unflattenTel` is still its inverse.
        let back = unflatten_tel(&mut f.t, Tier::Persistent, &[sym(0), sym(1)], &flat);
        assert_eq!(back.entries[0].dom, d0);
        assert_eq!(back.entries[1].dom, d1);
    }

    #[test]
    fn tele_apply_instantiates_the_prefix() {
        let mut f = fix();
        let v0 = f.t.var(Tier::Persistent, 0, &[]);
        let d0 = f.dom(Tier::Persistent, f.ty.term);
        let d1 = f.dom(Tier::Persistent, v0);
        let tel = Tele {
            entries: vec![
                TeleEntry {
                    name: sym(0),
                    dom: d0,
                },
                TeleEntry {
                    name: sym(1),
                    dom: d1,
                },
            ],
        };
        let u = f.t.var(Tier::Scratch, 42, &[]);
        let out = tele_apply_tele(&mut f.t, Tier::Scratch, &tel, &[u]);
        assert_eq!(out.len(), 1, "one entry was consumed");
        assert_eq!(
            f.t.dom(out.entries[0].dom).value,
            u,
            "the remaining entry's reference to the consumed variable was substituted"
        );
    }

    #[test]
    fn tele_view_normalises_non_dependent_codomains() {
        let mut f = fix();
        let d = f.dom(Tier::Persistent, f.ty.term);
        // A -> B, with B closed, so the codomain is NoAbs.
        let fun_term = f.t.pi(
            Tier::Persistent,
            d,
            Abs {
                name: sym(0),
                kind: AbsKind::NoAbs,
                body: f.ty,
            },
        );
        let fun = Type {
            sort: f.set0,
            term: fun_term,
        };
        let (tel, body) = tele_view(&mut f.t, fun);
        assert_eq!(tel.len(), 1);
        // The body was raised into the extended context, so the view's index
        // space is uniform whether or not the binder was dependent.
        assert_eq!(body.term, f.ty.term, "a closed body raises to itself");
    }
}
