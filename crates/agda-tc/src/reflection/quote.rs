//! `Agda.TypeChecking.Quote`: internal syntax to reflected syntax.
//!
//! [`QuotingKit::new`] is `quotingKit`: it reads every builtin the kit needs
//! up front, exactly as upstream's `do` block does, so a module that has not
//! bound one gets upstream's `NoBindingForBuiltin` rather than a partial kit.
//! The `quote*` methods are the kit's `where`-bound functions, one for one.
//!
//! The walk is a structural recursion with a depth budget
//! ([`super::depth_check`]), the arrangement `generalize::instantiate_full`
//! uses: the term is user-sized, the budget is what keeps it off an
//! unbounded Rust stack.
//!
//! # Refused rather than quoted
//!
//! * a `Def` of an **extended lambda**: upstream quotes it as `pat-lam` by
//!   reading `funExtLam`, which this port's `check_extended_lambda` does not
//!   record, so there is nothing to tell it from an ordinary function by;
//! * a `Var` whose spine has a projection, and `Quantity1` (both
//!   `__IMPOSSIBLE__` upstream);
//! * `Dummy` (`__IMPOSSIBLE__` upstream).

use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::builtin::{get_builtin_, require_levels, LevelKit};
use crate::monad::state::{Defn, Definition};
use crate::syntax_internal::{
    AbsKind, ArgInfoId, Clause, DeBruijnPattern, Elim, LevelId, PatOrigin, Pattern, QNameId, Sort,
    Telescope, Term, TermId, Tier, Type, Univ,
};
use agda_syntax::builtin::BuiltinId as B;
use agda_syntax::common::{Hiding, Quantity, Relevance};
use agda_syntax::literal::Literal;

/// `QuotingKit`, with the builtin terms it closes over.
pub struct QuotingKit {
    hidden: TermId,
    instance_h: TermId,
    visible: TermId,
    relevant: TermId,
    irrelevant: TermId,
    quantity0: TermId,
    quantity_w: TermId,
    modality: TermId,
    nil: TermId,
    cons: TermId,
    abs: TermId,
    arg: TermId,
    arginfo: TermId,
    var: TermId,
    lam: TermId,
    meta: TermId,
    def: TermId,
    con: TermId,
    pi: TermId,
    sort: TermId,
    lit: TermId,
    lit_nat: TermId,
    lit_word64: TermId,
    lit_float: TermId,
    lit_char: TermId,
    lit_string: TermId,
    lit_qname: TermId,
    lit_meta: TermId,
    set: TermId,
    set_lit: TermId,
    prop: TermId,
    prop_lit: TermId,
    inf: TermId,
    unsupported_sort: TermId,
    unsupported: TermId,
    extlam: TermId,
    normal_clause: TermId,
    absurd_clause: TermId,
    var_p: TermId,
    con_p: TermId,
    dot_p: TermId,
    lit_p: TermId,
    proj_p: TermId,
    absurd_p: TermId,
    lkit: LevelKit,
    /// `ePrintingPatternLambdas`: the pattern-matching lambdas whose clauses
    /// are being quoted right now (`isSeenPatLam`).
    seen_pat_lams: std::cell::RefCell<Vec<QNameId>>,
    /// `isReconstructed` (`withReconstructed`); `False` outside the TC monad.
    pub reconstructed: bool,
}

impl QuotingKit {
    /// `quotingKit`.
    pub fn new(tc: &mut Tc<'_>) -> TCM<QuotingKit> {
        let g = |tc: &mut Tc<'_>, b| get_builtin_(tc.st, b);
        // Every builtin upstream's `do` block reads, in its order, including
        // the ones only `quoteDefn`/`quotePat`/`quoteClause` use: a missing one
        // is `NoBindingForBuiltin` at kit construction, as upstream.
        for b in [
            B::BuiltinAgdaTermExtLam,
            B::BuiltinAgdaTermMeta,
            B::BuiltinAgdaClauseClause,
            B::BuiltinAgdaClauseAbsurd,
            B::BuiltinAgdaPatVar,
            B::BuiltinAgdaPatCon,
            B::BuiltinAgdaPatDot,
            B::BuiltinAgdaPatLit,
            B::BuiltinAgdaPatProj,
            B::BuiltinAgdaPatAbsurd,
            B::BuiltinLevelSuc,
            B::BuiltinLevelMax,
            B::BuiltinZero,
            B::BuiltinSuc,
            B::BuiltinAgdaDefinitionFunDef,
            B::BuiltinAgdaDefinitionDataDef,
            B::BuiltinAgdaDefinitionRecordDef,
            B::BuiltinAgdaDefinitionPostulate,
            B::BuiltinAgdaDefinitionPrimitive,
            B::BuiltinAgdaDefinitionDataConstructor,
        ] {
            g(tc, b)?;
        }
        Ok(QuotingKit {
            hidden: g(tc, B::BuiltinHidden)?,
            instance_h: g(tc, B::BuiltinInstance)?,
            visible: g(tc, B::BuiltinVisible)?,
            relevant: g(tc, B::BuiltinRelevant)?,
            irrelevant: g(tc, B::BuiltinIrrelevant)?,
            quantity0: g(tc, B::BuiltinQuantity0)?,
            quantity_w: g(tc, B::BuiltinQuantityOmega)?,
            modality: g(tc, B::BuiltinModalityConstructor)?,
            nil: g(tc, B::BuiltinNil)?,
            cons: g(tc, B::BuiltinCons)?,
            abs: g(tc, B::BuiltinAbsAbs)?,
            arg: g(tc, B::BuiltinArgArg)?,
            arginfo: g(tc, B::BuiltinArgArgInfo)?,
            var: g(tc, B::BuiltinAgdaTermVar)?,
            lam: g(tc, B::BuiltinAgdaTermLam)?,
            meta: g(tc, B::BuiltinAgdaTermMeta)?,
            def: g(tc, B::BuiltinAgdaTermDef)?,
            con: g(tc, B::BuiltinAgdaTermCon)?,
            pi: g(tc, B::BuiltinAgdaTermPi)?,
            sort: g(tc, B::BuiltinAgdaTermSort)?,
            lit: g(tc, B::BuiltinAgdaTermLit)?,
            lit_nat: g(tc, B::BuiltinAgdaLitNat)?,
            // `litWord64 <- primAgdaLitNat`: **upstream's own line**, and it
            // is transcribed as written.  A quoted `Word64` literal is
            // `nat (lit w)` in agda 2.9.0, not `word64 (lit w)`.
            lit_word64: g(tc, B::BuiltinAgdaLitNat)?,
            lit_float: g(tc, B::BuiltinAgdaLitFloat)?,
            lit_char: g(tc, B::BuiltinAgdaLitChar)?,
            lit_string: g(tc, B::BuiltinAgdaLitString)?,
            lit_qname: g(tc, B::BuiltinAgdaLitQName)?,
            lit_meta: g(tc, B::BuiltinAgdaLitMeta)?,
            set: g(tc, B::BuiltinAgdaSortSet)?,
            set_lit: g(tc, B::BuiltinAgdaSortLit)?,
            prop: g(tc, B::BuiltinAgdaSortProp)?,
            prop_lit: g(tc, B::BuiltinAgdaSortPropLit)?,
            inf: g(tc, B::BuiltinAgdaSortInf)?,
            unsupported_sort: g(tc, B::BuiltinAgdaSortUnsupported)?,
            unsupported: g(tc, B::BuiltinAgdaTermUnsupported)?,
            extlam: g(tc, B::BuiltinAgdaTermExtLam)?,
            normal_clause: g(tc, B::BuiltinAgdaClauseClause)?,
            absurd_clause: g(tc, B::BuiltinAgdaClauseAbsurd)?,
            var_p: g(tc, B::BuiltinAgdaPatVar)?,
            con_p: g(tc, B::BuiltinAgdaPatCon)?,
            dot_p: g(tc, B::BuiltinAgdaPatDot)?,
            lit_p: g(tc, B::BuiltinAgdaPatLit)?,
            proj_p: g(tc, B::BuiltinAgdaPatProj)?,
            absurd_p: g(tc, B::BuiltinAgdaPatAbsurd)?,
            lkit: require_levels(tc.st)?,
            seen_pat_lams: std::cell::RefCell::new(Vec::new()),
            reconstructed: false,
        })
    }

    /* -- the combinators ------------------------------------------------ */

    /// `t @@ u`, iterated: `apply t [defaultArg u1, defaultArg u2, ...]`.
    fn ap(&self, tc: &mut Tc<'_>, f: TermId, args: &[TermId]) -> TermId {
        let info = tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        let es: Vec<Elim> = args.iter().map(|&a| Elim::Apply(info, a)).collect();
        crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &es)
    }

    fn lit_term(tc: &mut Tc<'_>, l: Literal) -> TermId {
        let li = tc.st.terms.intern_literal(l);
        tc.st.terms.lit(Tier::Scratch, li)
    }

    /// `quoteString`.
    fn quote_string(tc: &mut Tc<'_>, s: &str) -> TermId {
        Self::lit_term(tc, Literal::LitString(s.into()))
    }

    /// `quoteNat`.
    fn quote_nat(tc: &mut Tc<'_>, n: u64) -> TermId {
        Self::lit_term(tc, Literal::LitNat(n.into()))
    }

    /// `quoteString` of a binder name: an `Abs`, a clause-telescope entry or
    /// a context entry.  This is where a program reads a binder name back,
    /// so it is where the name `pickName` could not determine
    /// ([`super::unquote::PICKED_NAME_UNKNOWN`]) is refused.
    pub fn quote_binder_name(tc: &mut Tc<'_>, name: agda_utils::Symbol) -> TCM<TermId> {
        let s = agda_utils::resolve(name);
        super::unquote::refuse_unknown_picked_name(&s)?;
        Ok(Self::quote_string(tc, &s))
    }

    /// `quoteString`, for the TC primitives.
    pub fn quote_string_pub(tc: &mut Tc<'_>, s: &str) -> TermId {
        Self::quote_string(tc, s)
    }

    /// `arg !@ quoteArgInfo i @@ pure t`, with `t` already quoted.
    pub fn quote_arg_pub(&self, tc: &mut Tc<'_>, i: ArgInfoId, t: TermId) -> TCM<TermId> {
        let qi = self.quote_arg_info(tc, i)?;
        Ok(self.ap(tc, self.arg, &[qi, t]))
    }

    /// `quoteQuantity`, for `quoteDefn`.
    pub fn quote_quantity_pub(&self, q: Quantity) -> TCM<TermId> {
        self.quote_quantity(q)
    }

    /// `quoteName x = Lit (LitQName x)`.
    /// `x` keeps its occurrence's spelling ([`Terms::lit_qname`]).
    pub fn quote_name(tc: &mut Tc<'_>, x: QNameId) -> TermId {
        let li = tc.st.terms.lit_qname(x);
        tc.st.terms.lit(Tier::Scratch, li)
    }

    /// `list = foldr (\ a as -> cons !@ a @@ as) (pure nil)`.
    pub fn list(&self, tc: &mut Tc<'_>, items: Vec<TermId>) -> TermId {
        let mut acc = self.nil;
        for a in items.into_iter().rev() {
            acc = self.ap(tc, self.cons, &[a, acc]);
        }
        acc
    }

    fn quote_hiding(&self, h: Hiding) -> TermId {
        match h {
            Hiding::Hidden => self.hidden,
            Hiding::Instance(_) => self.instance_h,
            Hiding::NotHidden => self.visible,
        }
    }

    fn quote_relevance(&self, r: Relevance) -> TermId {
        match r {
            Relevance::Relevant(_) | Relevance::ShapeIrrelevant(_) => self.relevant,
            Relevance::Irrelevant(_) => self.irrelevant,
        }
    }

    fn quote_quantity(&self, q: Quantity) -> TCM<TermId> {
        match q {
            Quantity::Quantity0(_) => Ok(self.quantity0),
            Quantity::Quantityω(_) => Ok(self.quantity_w),
            // `quoteQuantity (Quantity1 _) = __IMPOSSIBLE__`.
            Quantity::Quantity1(_) => Err(TCErr::NotImplemented(
                "quoting a linear (@1) quantity (__IMPOSSIBLE__ upstream)",
            )),
        }
    }

    /// `quoteArgInfo (ArgInfo h m _ _ _) = arginfo !@ quoteHiding h @@ quoteModality m`.
    fn quote_arg_info(&self, tc: &mut Tc<'_>, i: ArgInfoId) -> TCM<TermId> {
        let ai = tc.st.terms.arg_info(i).clone();
        let h = self.quote_hiding(ai.hiding);
        let r = self.quote_relevance(ai.modality.relevance);
        let q = self.quote_quantity(ai.modality.quantity)?;
        let m = self.ap(tc, self.modality, &[r, q]);
        Ok(self.ap(tc, self.arginfo, &[h, m]))
    }

    /// `quoteLit`.
    fn quote_lit(&self, tc: &mut Tc<'_>, l: &Literal) -> TCM<TermId> {
        let c = match l {
            Literal::LitNat(_) => self.lit_nat,
            Literal::LitWord64(_) => self.lit_word64,
            Literal::LitFloat(_) => self.lit_float,
            Literal::LitChar(_) => self.lit_char,
            Literal::LitString(_) => self.lit_string,
            Literal::LitQName(_) => self.lit_qname,
            Literal::LitMeta(_) => self.lit_meta,
        };
        let v = Self::lit_term(tc, l.clone());
        Ok(self.ap(tc, c, &[v]))
    }

    /// The summands of a level in **upstream's** order.
    ///
    /// Upstream's `levelMax` keeps the `PlusLevel`s sorted by `Ord Term` on
    /// the atom (`MapS.toAscList`, `TypeChecking/Substitute.hs:2025`), and
    /// that order is visible in a quoted level: `Set (l ⊔ m)` quotes as
    /// `set (def _⊔_ (var 1 ∷ var 0 ∷ []))`.  This port's
    /// `canonical_summands` sorts by `syntax_internal::ord::compare_term`,
    /// whose order on names, literals and handles is this session's interning
    /// order, so the order is recomputed here with
    /// [`compare_term_upstream`](crate::syntax_internal::ord::compare_term_upstream),
    /// which answers only where its answer is upstream's (`instance Ord
    /// Term`, `Substitute.hs:1652`; `instance Ord PlusLevel` compares the
    /// atom, then the offset): variables by descending index (#2765) and then
    /// their eliminations, metavariables of the module being checked by
    /// creation order (upstream's `MetaId` counter order), and names of one
    /// module by `NameId` counter.  Names of two modules, literals,
    /// `ArgInfo`s and an import's metas are refused.
    fn upstream_summand_order(
        tc: &mut Tc<'_>,
        ps: &[crate::syntax_internal::PlusLevel],
    ) -> TCM<Vec<crate::syntax_internal::PlusLevel>> {
        let mut keyed: Vec<(TermId, crate::syntax_internal::PlusLevel)> = Vec::with_capacity(ps.len());
        for p in ps {
            let a = crate::reduce::instantiate(tc, p.atom)?;
            keyed.push((a, *p));
        }
        let st = &*tc.st;
        let meta_ok = |m: agda_syntax::common::MetaId| {
            let mv = st.meta(m);
            mv.instantiation.is_open() && mv.frozen == crate::monad::base::Frozen::Instantiable
        };
        // Insertion sort with a fallible comparison: a handful of summands.
        let mut out: Vec<(TermId, crate::syntax_internal::PlusLevel)> = Vec::with_capacity(keyed.len());
        for (a, p) in keyed {
            let mut at = out.len();
            for (i, (b, q)) in out.iter().enumerate() {
                let o = crate::syntax_internal::ord::compare_term_upstream(&st.terms, &meta_ok, a, *b)
                    .map_err(|_| {
                        TCErr::NotImplemented(
                            "quoting a level whose summand order upstream decides by NameIds of two \
                             modules, literals, ArgInfos or an imported metavariable (Ord Term in \
                             TypeChecking/Substitute.hs)",
                        )
                    })?
                    .then(p.n.cmp(&q.n));
                if o == std::cmp::Ordering::Less {
                    at = i;
                    break;
                }
            }
            out.insert(at, (a, p));
        }
        Ok(out.into_iter().map(|(_, p)| p).collect())
    }

    /// `unlevelWithKit` (`TypeChecking/Level.hs`).
    fn unlevel(&self, tc: &mut Tc<'_>, l: LevelId) -> TCM<TermId> {
        let lv = tc.st.terms.level(l);
        let ps = tc.st.terms.level_plus(l).to_vec();
        let ps = Self::upstream_summand_order(tc, &ps)?;
        let k = self.lkit;
        let un_const = |tc: &mut Tc<'_>, n: u32| {
            let mut t = k.zero(&mut tc.st.terms);
            for _ in 0..n {
                t = k.suc(&mut tc.st.terms, t);
            }
            t
        };
        let un_plus = |tc: &mut Tc<'_>, n: u32, a: TermId| {
            let mut t = a;
            for _ in 0..n {
                t = k.suc(&mut tc.st.terms, t);
            }
            t
        };
        Ok(match (lv.constant, ps.as_slice()) {
            (m, []) => un_const(tc, m),
            (0, [a]) => un_plus(tc, a.n, a.atom),
            (m, _) => {
                let mut parts = Vec::new();
                if m > 0 {
                    parts.push(un_const(tc, m));
                }
                for p in &ps {
                    parts.push(un_plus(tc, p.n, p.atom));
                }
                // `foldl1 max`.
                let mut acc = parts[0];
                for &p in &parts[1..] {
                    acc = k.max(&mut tc.st.terms, acc, p);
                }
                acc
            }
        })
    }

    /// `quoteSortLevelTerm fromLit fromLevel l`.
    fn quote_sort_level(
        &self,
        tc: &mut Tc<'_>,
        from_lit: TermId,
        from_level: TermId,
        l: LevelId,
        d: u32,
    ) -> TCM<TermId> {
        let lv = tc.st.terms.level(l);
        if tc.st.terms.level_plus(l).is_empty() {
            // `ClosedLevel n`.
            let n = Self::quote_nat(tc, u64::from(lv.constant));
            return Ok(self.ap(tc, from_lit, &[n]));
        }
        let t = self.unlevel(tc, l)?;
        let q = self.quote_term_d(tc, t, d + 1)?;
        Ok(self.ap(tc, from_level, &[q]))
    }

    /// `quoteSort`.
    fn quote_sort(&self, tc: &mut Tc<'_>, s: crate::syntax_internal::SortId, d: u32) -> TCM<TermId> {
        let s = crate::reduce::instantiate_sort(tc, s)?;
        match tc.st.terms.view_sort(s) {
            Sort::Univ(Univ::UType, l) => self.quote_sort_level(tc, self.set_lit, self.set, l, d),
            Sort::Univ(Univ::UProp, l) => {
                self.quote_sort_level(tc, self.prop_lit, self.prop, l, d)
            }
            Sort::Inf(Univ::UType, n) => {
                let n = Self::quote_nat(tc, u64::from(n));
                Ok(self.ap(tc, self.inf, &[n]))
            }
            Sort::DummyS(..) => Err(TCErr::NotImplemented(
                "quoting a dummy sort (__IMPOSSIBLE__ upstream)",
            )),
            // `SSet`, `Inf UProp/USSet`, `SizeUniv`, `LockUniv`, `LevelUniv`,
            // `IntervalUniv`, `PiSort`, `FunSort`, `UnivSort`, `MetaS`,
            // `DefS`: all `pure unsupportedSort`.
            _ => Ok(self.unsupported_sort),
        }
    }

    /// `quoteType (El _ t) = quoteTerm t`.
    pub fn quote_type(&self, tc: &mut Tc<'_>, t: Type) -> TCM<TermId> {
        self.quote_term_d(tc, t.term, 0)
    }

    fn quote_type_d(&self, tc: &mut Tc<'_>, t: Type, d: u32) -> TCM<TermId> {
        self.quote_term_d(tc, t.term, d)
    }

    /// `quoteDom quoteType`.
    pub fn quote_dom(&self, tc: &mut Tc<'_>, dom: crate::syntax_internal::DomId) -> TCM<TermId> {
        self.quote_dom_d(tc, dom, 0)
    }

    fn quote_dom_d(
        &self,
        tc: &mut Tc<'_>,
        dom: crate::syntax_internal::DomId,
        d: u32,
    ) -> TCM<TermId> {
        let dm = *tc.st.terms.dom(dom);
        let i = self.quote_arg_info(tc, dm.info)?;
        let t = self.quote_term_d(tc, dm.value, d + 1)?;
        Ok(self.ap(tc, self.arg, &[i, t]))
    }

    /// `quoteArg quoteTerm`.
    fn quote_arg(&self, tc: &mut Tc<'_>, i: ArgInfoId, t: TermId, d: u32) -> TCM<TermId> {
        let qi = self.quote_arg_info(tc, i)?;
        let qt = self.quote_term_d(tc, t, d + 1)?;
        Ok(self.ap(tc, self.arg, &[qi, qt]))
    }

    /// `allApplyElims`, or a refusal naming the upstream `__IMPOSSIBLE__`.
    fn apply_args(tc: &mut Tc<'_>, t: TermId) -> Option<Vec<(ArgInfoId, TermId)>> {
        let mut out = Vec::new();
        let def_info = tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
        for e in tc.st.terms.spine(t).to_vec() {
            match e {
                Elim::Apply(i, a) => out.push((i, a)),
                // `isApplyElim (IApply _ _ r) = Just (defaultArg r)`.
                Elim::IApply(_, _, r) => out.push((def_info, r)),
                Elim::Proj(..) => return None,
            }
        }
        Some(out)
    }

    /// `defParameters def r`: one `arg info unknown` per dropped parameter.
    fn def_parameters(&self, tc: &mut Tc<'_>, def: &Definition) -> TCM<Vec<TermId>> {
        if self.reconstructed {
            return Ok(Vec::new());
        }
        // `AbstractDefn{} -> 0 -- not impossible when quoting, PR #7828`.
        let np = if matches!(def.the_def, Defn::AbstractDefn(_)) {
            0
        } else {
            crate::polarity::dropped_pars(def)
        };
        // `TelV tel _ = telView' (defType def)`: the Pi prefix, unreduced.
        let mut infos = Vec::new();
        let mut t = def.ty.get().term;
        while infos.len() < np {
            match tc.st.terms.view(t) {
                Term::Pi(dom, cod) => {
                    infos.push(tc.st.terms.dom(dom).info);
                    t = cod.body.term;
                }
                _ => break,
            }
        }
        let mut out = Vec::with_capacity(infos.len());
        for i in infos {
            let qi = self.quote_arg_info(tc, i)?;
            out.push(self.ap(tc, self.arg, &[qi, self.unsupported]));
        }
        Ok(out)
    }

    /// `getDefFreeVars x`.
    fn def_free_vars(tc: &mut Tc<'_>, x: QNameId) -> usize {
        let m = tc.st.terms.qname(x).module_name.clone();
        let m = tc.st.side.intern_module(m);
        crate::rules::decl::get_module_free_vars(tc, m)
    }

    /// `quoteAbs q (Abs s t)` / `(NoAbs s t)`.
    fn quote_abs_term(
        &self,
        tc: &mut Tc<'_>,
        name: agda_utils::Symbol,
        kind: AbsKind,
        body: TermId,
        d: u32,
    ) -> TCM<TermId> {
        let s = Self::quote_binder_name(tc, name)?;
        let body = if kind == AbsKind::NoAbs {
            crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, body)
        } else {
            body
        };
        let q = self.quote_term_d(tc, body, d + 1)?;
        Ok(self.ap(tc, self.abs, &[s, q]))
    }

    /* -- clauses (Quote.hs:199-241) ------------------------------------ */

    /// `quotePats ps = list $ map (quoteArg quotePat . fmap namedThing) ps`.
    fn quote_pats(
        &self,
        tc: &mut Tc<'_>,
        ps: &[agda_syntax::common::NamedArg<DeBruijnPattern>],
        d: u32,
    ) -> TCM<TermId> {
        let mut out = Vec::with_capacity(ps.len());
        for p in ps {
            let i = tc.st.terms.intern_arg_info(p.info.clone());
            let qi = self.quote_arg_info(tc, i)?;
            let qp = self.quote_pat(tc, &p.thing.thing, d + 1)?;
            out.push(self.ap(tc, self.arg, &[qi, qp]));
        }
        Ok(self.list(tc, out))
    }

    /// `quotePat`.
    fn quote_pat(&self, tc: &mut Tc<'_>, p: &DeBruijnPattern, d: u32) -> TCM<TermId> {
        super::depth_check(tc, d, "quotePat")?;
        Ok(match p {
            // `quotePat p@(VarP _ x) | patternOrigin p == Just PatOAbsurd =
            //    absurdP !@! quoteNat (dbPatVarIndex x)`;
            // `quotePat (VarP o x) = varP !@! quoteNat (dbPatVarIndex x)`.
            Pattern::VarP(i, x) => {
                let absurd = tc.st.terms.pattern_info(*i).origin == PatOrigin::PatOAbsurd;
                let n = Self::quote_nat(tc, u64::from(x.index));
                self.ap(tc, if absurd { self.absurd_p } else { self.var_p }, &[n])
            }
            // `quotePat (DotP _ t) = dotP !@ quoteTerm t`, on the
            // eta-contracted term upstream's clause holds (see
            // [`Self::quote_clause`]).
            Pattern::DotP(_, t) => {
                let t = super::eta::eta_contract(tc, *t)?;
                let q = self.quote_term_d(tc, t, d + 1)?;
                self.ap(tc, self.dot_p, &[q])
            }
            // `quotePat (ConP c _ ps) = conP !@ quoteQName (conName c) @@ quotePats ps`.
            Pattern::ConP(c, _, ps) => {
                let name = tc.st.terms.con_head(*c).name;
                let qn = Self::quote_name(tc, name);
                let qps = self.quote_pats(tc, ps, d + 1)?;
                self.ap(tc, self.con_p, &[qn, qps])
            }
            // `quotePat (LitP _ l) = litP !@ quoteLit l`.
            Pattern::LitP(_, l) => {
                let l = tc.st.terms.literal(*l).into_owned();
                // Upstream's LHS checker runs `expandLitPattern`, so a natural
                // number literal pattern is stored as `suc (… zero)` and
                // quoted as constructor patterns. This port keeps the literal
                // (`rules::lhs` splits on it), so it would be quoted as
                // `lit (nat n)`. Refused.
                if matches!(l, Literal::LitNat(_)) {
                    return Err(TCErr::NotImplemented(
                        "quoting a natural-number literal pattern (upstream's clause \
                         holds expandLitPattern's constructor form)",
                    ));
                }
                let q = self.quote_lit(tc, &l)?;
                self.ap(tc, self.lit_p, &[q])
            }
            // `quotePat (ProjP _ x) = projP !@ quoteQName x`.
            Pattern::ProjP(_, x) => {
                let qn = Self::quote_name(tc, *x);
                self.ap(tc, self.proj_p, &[qn])
            }
            // "#4763: quote IApply co/patterns as though they were variables".
            Pattern::IApplyP(_, _, _, x) => {
                let n = Self::quote_nat(tc, u64::from(x.index));
                self.ap(tc, self.var_p, &[n])
            }
            // `quotePat DefP{} = pure unsupported`.
            Pattern::DefP(..) => self.unsupported,
        })
    }

    /// `quoteTelescope tel = quoteList quoteTelEntry $ telToList tel`, with
    /// `quoteTelEntry dom@(unDom -> (x, t)) =
    ///    Con sigmaCon ConOSystem [] !@! quoteString x @@ quoteDom quoteType (fmap snd dom)`.
    fn quote_telescope(&self, tc: &mut Tc<'_>, tel: &Telescope, d: u32) -> TCM<TermId> {
        let mut items = Vec::with_capacity(tel.len());
        for e in &tel.entries {
            // `SigmaKit{ sigmaCon } <- fromMaybe __IMPOSSIBLE__ <$> getSigmaKit`.
            let Some(sigma) = crate::primitive::build::get_sigma_kit(tc)? else {
                return Err(TCErr::NotImplemented(
                    "quoting a clause telescope with no SIGMA bound (__IMPOSSIBLE__ upstream)",
                ));
            };
            let s = Self::quote_binder_name(tc, e.name)?;
            let qd = self.quote_dom_d(tc, e.dom, d)?;
            let con = tc.st.terms.con(
                Tier::Scratch,
                sigma.con,
                agda_syntax::common::ConOrigin::ConOSystem,
                &[],
            );
            items.push(self.ap(tc, con, &[s, qd]));
        }
        Ok(self.list(tc, items))
    }

    /// `quoteClause proj cl`, for `proj = Left _` (not a projection-like
    /// function; the `Right p` arm's #5128 parameter restoration is refused by
    /// the callers).
    ///
    /// ```haskell
    /// case body of
    ///   Nothing -> absurdClause !@ quoteTelescope tel @@ quotePats ps'
    ///   Just b  -> normalClause !@ quoteTelescope tel @@ quotePats ps' @@ quoteTerm b
    /// ```
    pub fn quote_clause(&self, tc: &mut Tc<'_>, cl: &Clause) -> TCM<TermId> {
        self.quote_clause_d(tc, cl, 0)
    }

    /// [`Self::quote_clause`] at depth `d`: a pat-lam's clauses are quoted
    /// from inside the term walk, and the depth budget carries over.
    fn quote_clause_d(&self, tc: &mut Tc<'_>, cl: &Clause, d: u32) -> TCM<TermId> {
        // An absurd clause has at least one absurd pattern upstream, quoted
        // `absurd i`. This port marks them only when it can
        // (`rules::lhs::mark_absurd_origins`); with none marked, every one of
        // them would come out `var i`, so the clause is refused.
        if cl.body.is_none() && !has_absurd_origin(tc, &cl.named_pats) {
            return Err(TCErr::NotImplemented(
                "quoting an absurd clause whose absurd pattern this port did not mark \
                 (transferOrigins' PatOAbsurd)",
            ));
        }
        // Upstream's stored clauses have been through `instantiateFull`
        // (`checkFunDef'`, `Rules/Def.hs:355`), whose `Term` instance ends in
        // `etaOnce` (`Reduce.hs:1629`): every subterm of the telescope, the
        // dot patterns and the body is eta-contracted. This port's clauses
        // are not, so the contraction is done here, before quoting.
        let mut tel = cl.tel.clone();
        for e in tel.entries.iter_mut() {
            let dm = *tc.st.terms.dom(e.dom);
            let value = super::eta::eta_contract(tc, dm.value)?;
            e.dom = tc
                .st
                .terms
                .alloc_dom(Tier::Scratch, crate::syntax_internal::Dom { value, ..dm });
        }
        let qtel = self.quote_telescope(tc, &tel, d)?;
        let qps = self.quote_pats(tc, &cl.named_pats, d)?;
        Ok(match cl.body {
            None => self.ap(tc, self.absurd_clause, &[qtel, qps]),
            Some(b) => {
                let b = super::eta::eta_contract(tc, b)?;
                let qb = self.quote_term_d(tc, b, d)?;
                self.ap(tc, self.normal_clause, &[qtel, qps, qb])
            }
        })
    }

    /// `agdaDefinitionFunDef`, for `quoteDefn`.
    pub fn quote_clauses(&self, tc: &mut Tc<'_>, cs: &[Clause]) -> TCM<TermId> {
        let mut out = Vec::with_capacity(cs.len());
        for c in cs {
            out.push(self.quote_clause(tc, c)?);
        }
        Ok(self.list(tc, out))
    }

    /// `quoteTerm`'s second `qx` arm, for an absurd lambda
    /// (`rules::term::make_absurd_lambda`):
    ///
    /// ```haskell
    /// qx df@Function{ funExtLam = Just (ExtLamInfo _ True Strict.Nothing)
    ///               , funCompiled = Just Fail{}, funClauses = [cl] }
    ///   | not isSeenPatLam = locallyTC ePrintingPatternLambdas (x :) $ do
    ///       let n = length (namedClausePats cl) - 1
    ///           pars = take n ts
    ///       extlam !@ list [quoteClause (Left ()) $ cl `apply` pars ]
    ///              @@ list (drop n $ map (quoteArg quoteTerm) ts)
    /// ```
    ///
    /// This port does not record `funExtLam`; the generated name plus the
    /// shape `make_absurd_lambda` builds stands in for it. `isSeenPatLam` is
    /// moot: the clause has no body to come back through.
    ///
    /// `cl `apply` pars` is done directly. The first `n` patterns are the
    /// context variables `make_absurd_lambda` puts there, so applying them
    /// instantiates the first `n` telescope entries and drops those
    /// patterns; the remaining `absurdP 0` is unchanged. Fewer than `n`
    /// arguments, or a clause of any other shape, is refused.
    fn quote_absurd_lambda(
        &self,
        tc: &mut Tc<'_>,
        defn: &Definition,
        ts: &[(ArgInfoId, TermId)],
        d: u32,
    ) -> TCM<TermId> {
        let refuse = || {
            Err(TCErr::NotImplemented(
                "quoting an absurd lambda that is not in make_absurd_lambda's shape \
                 or is under-applied (Quote.hs pat-lam arm, Apply Clause)",
            ))
        };
        let Defn::Function(fd) = &defn.the_def else { return refuse() };
        let compiled_fail = fd.compiled.is_some_and(|cc| {
            matches!(
                tc.st.cc_tree(cc).as_deref(),
                Some(crate::compiled_clause::CompiledClauses::Fail(_))
            )
        });
        if !compiled_fail || fd.clauses.len() != 1 {
            return refuse();
        }
        let cl = fd.clauses[0].clone();
        let m = cl.named_pats.len();
        if m == 0 || cl.tel.len() != m || cl.body.is_some() {
            return refuse();
        }
        let n = m - 1;
        if ts.len() < n {
            return refuse();
        }
        // The leading `n` patterns must be exactly the context variables, in
        // telescope order, and the last the absurd pattern on the last entry.
        for (j, p) in cl.named_pats.iter().enumerate() {
            match &p.thing.thing {
                Pattern::VarP(_, x) if x.index as usize == m - 1 - j => {}
                _ => return refuse(),
            }
        }
        let pars: Vec<TermId> = ts[..n].iter().map(|&(_, a)| a).collect();
        let tel = crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &cl.tel, &pars);
        let applied = Clause {
            tel,
            named_pats: cl.named_pats[n..].to_vec().into_boxed_slice(),
            ..cl
        };
        let qc = self.quote_clause(tc, &applied)?;
        let cs = self.list(tc, vec![qc]);
        let mut rest = Vec::with_capacity(ts.len() - n);
        for &(i, a) in &ts[n..] {
            rest.push(self.quote_arg(tc, i, a, d)?);
        }
        let args = self.list(tc, rest);
        Ok(self.ap(tc, self.extlam, &[cs, args]))
    }

    /// `quoteTerm`'s first `qx` arm (`Quote.hs:271`), for a pattern-matching
    /// lambda:
    ///
    /// ```haskell
    /// qx Function{ funExtLam = Just (ExtLamInfo m False Strict.Nothing), funClauses = cs }
    ///   | not isSeenPatLam = locallyTC ePrintingPatternLambdas (x :) $ do
    ///       unless (null conOrProjPars) __IMPOSSIBLE__
    ///       cs <- return $ filter (not . generatedClause) cs
    ///       n <- size <$> lookupSection m
    ///       let (pars, args) = splitAt n ts
    ///       extlam !@ list (map (quoteClause (Left ()) . (`apply` pars)) cs)
    ///              @@ list (map (quoteArg quoteTerm) args)
    /// ```
    ///
    /// `n` is the recorded section size (`FunctionData::ext_lam`).  The
    /// definition is a `Function` (never projection-like), so
    /// `conOrProjPars` is empty.  Fewer than `n` arguments is refused rather
    /// than quoted as a partially applied clause; `apply` is
    /// [`apply_clause`].
    fn quote_pat_lam(
        &self,
        tc: &mut Tc<'_>,
        x: QNameId,
        cs: &[Clause],
        n: u32,
        ts: &[(ArgInfoId, TermId)],
        d: u32,
    ) -> TCM<TermId> {
        let n = n as usize;
        if ts.len() < n {
            return Err(TCErr::NotImplemented(
                "quoting a pattern-matching lambda applied to fewer arguments than its \
                 lambda-lifted context (Quote.hs pat-lam arm, splitAt n ts)",
            ));
        }
        let pars: Vec<TermId> = ts[..n].iter().map(|&(_, a)| a).collect();
        self.seen_pat_lams.borrow_mut().push(x);
        let r = (|| {
            let mut qcs = Vec::with_capacity(cs.len());
            for c in cs {
                // `filter (not . generatedClause)`, `generatedClause =
                // hasDefP . namedClausePats`.
                if crate::iapply_confluence::has_def_p(&c.named_pats) {
                    continue;
                }
                let c = apply_clause(tc, c.clone(), &pars)?;
                qcs.push(self.quote_clause_d(tc, &c, d + 1)?);
            }
            let qcs = self.list(tc, qcs);
            let mut rest = Vec::with_capacity(ts.len() - n);
            for &(i, a) in &ts[n..] {
                rest.push(self.quote_arg(tc, i, a, d)?);
            }
            let args = self.list(tc, rest);
            Ok(self.ap(tc, self.extlam, &[qcs, args]))
        })();
        self.seen_pat_lams.borrow_mut().pop();
        r
    }

    /// `quoteTerm`.
    pub fn quote_term(&self, tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
        self.quote_term_d(tc, v, 0)
    }

    fn quote_term_d(&self, tc: &mut Tc<'_>, v: TermId, d: u32) -> TCM<TermId> {
        super::depth_check(tc, d, "quoteTerm")?;
        let v = crate::reduce::instantiate(tc, v)?;
        // `case unSpine v of`.
        let v = un_spine(tc, v);
        match tc.st.terms.view(v) {
            Term::Var(n, _) => {
                let Some(ts) = Self::apply_args(tc, v) else {
                    return Err(TCErr::NotImplemented(
                        "quoting a variable with a projection or path elimination \
                         (allApplyElims, __IMPOSSIBLE__ upstream)",
                    ));
                };
                let n = Self::quote_nat(tc, u64::from(n));
                let mut qs = Vec::with_capacity(ts.len());
                for (i, a) in ts {
                    qs.push(self.quote_arg(tc, i, a, d)?);
                }
                let args = self.list(tc, qs);
                Ok(self.ap(tc, self.var, &[n, args]))
            }
            Term::Lam(info, b) => {
                let h = self.quote_hiding(tc.st.terms.arg_info(info).hiding);
                let body = self.quote_abs_term(tc, b.name, b.kind, b.body, d)?;
                Ok(self.ap(tc, self.lam, &[h, body]))
            }
            Term::Def(x, _) => {
                let defn = const_info_visible(tc, x)?;
                let qname_str = tc.st.terms.qname(x).name.to_string();
                let Some(ts) = Self::apply_args(tc, v) else {
                    return Err(TCErr::NotImplemented(
                        "quoting a definition with a projection or path elimination \
                         (allApplyElims, __IMPOSSIBLE__ upstream)",
                    ));
                };
                // `qx Function{ funExtLam = Just (ExtLamInfo m False
                // Strict.Nothing), funClauses = cs } | not isSeenPatLam`.
                let seen = self.seen_pat_lams.borrow().contains(&x);
                let mut seen_fallback = false;
                if let Defn::Function(fd) = &defn.the_def {
                    match (fd.ext_lam, seen) {
                        // A system, `ExtLamInfo _ False (Strict.Just sys)`:
                        // neither pat-lam arm (`Quote.hs:271`, `:281`, both
                        // `Strict.Nothing`), so `qx _` (`Quote.hs:288-291`),
                        // `def (quote x) (drop n ts)` with `n =
                        // getDefFreeVars x`, below.
                        (Some((_, crate::monad::state::EXT_LAM_SYSTEM)), _) => {
                            seen_fallback = true;
                        }
                        (Some((n, 0)), false) => {
                            return self.quote_pat_lam(tc, x, &fd.clauses, n, &ts, d);
                        }
                        // `isSeenPatLam`: the lambda met inside its own
                        // clauses — a copattern lambda's `self` in a later
                        // field's type (`test/Succeed/Issue7332`) — falls
                        // through to `qx _`, `def (quote x) (drop n ts)`.
                        // Its name is `freshConcreteName`'s, which this port
                        // reproduces.  Taken only for the one case whose
                        // `drop n` is trivially right, no arguments and no
                        // free parameters; anything else is refused below.
                        (Some((_, 0)), true) => {
                            seen_fallback = ts.is_empty() && Self::def_free_vars(tc, x) == 0;
                        }
                        _ => {}
                    }
                }
                // Any other extended lambda: one checked on a flattened path
                // (no `funExtLam` recorded), or one met again inside its own
                // clauses with a spine.
                if qname_str.starts_with(".extendedlambda") && !seen_fallback {
                    return Err(TCErr::NotImplemented(
                        "quoting a pattern-matching lambda with no recorded funExtLam (checked \
                         on a flattened path) or met inside its own clauses (Quote.hs pat-lam arm)",
                    ));
                }
                if crate::conversion::is_absurd_lambda_name(tc, x) {
                    return self.quote_absurd_lambda(tc, &defn, &ts, d);
                }
                // A generated with-function (`with-<i>`, `-rewrite<i>`,
                // `-invert<i>`) is `qx _` like any other definition.  Its
                // name is `withFunctionName s = freshName_ (s ++ show i)` for
                // a fresh `NameId i` (`ConcreteToAbstract.hs:3532`), which
                // `primShowQName` prints; the scope checker mints it where
                // upstream does (`finish_rhs`), so `i` is upstream's
                // (`scripts/with-name-quote-oracle.sh`).
                let pars = self.def_parameters(tc, &defn)?;
                let n = Self::def_free_vars(tc, x);
                let mut all = pars;
                for (i, a) in ts {
                    all.push(self.quote_arg(tc, i, a, d)?);
                }
                let rest: Vec<TermId> = all.into_iter().skip(n).collect();
                let qn = Self::quote_name(tc, x);
                let args = self.list(tc, rest);
                Ok(self.ap(tc, self.def, &[qn, args]))
            }
            Term::Con(c, _, _) => {
                let Some(ts) = Self::apply_args(tc, v) else {
                    // `Con x ci es -> pure unsupported`.
                    return Ok(self.unsupported);
                };
                let cname = tc.st.terms.con_head(c).name;
                let cdef = const_info_visible(tc, cname)?;
                let n = Self::def_free_vars(tc, cname);
                let mut all = self.def_parameters(tc, &cdef)?;
                for (i, a) in ts {
                    all.push(self.quote_arg(tc, i, a, d)?);
                }
                let rest: Vec<TermId> = all.into_iter().skip(n).collect();
                let qn = Self::quote_name(tc, cname);
                let args = self.list(tc, rest);
                Ok(self.ap(tc, self.con, &[qn, args]))
            }
            Term::Pi(dom, cod) => {
                let a = self.quote_dom_d(tc, dom, d)?;
                let s = Self::quote_binder_name(tc, cod.name)?;
                let body = if cod.kind == AbsKind::NoAbs {
                    crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, cod.body.term)
                } else {
                    cod.body.term
                };
                let q = self.quote_type_d(
                    tc,
                    Type {
                        sort: cod.body.sort,
                        term: body,
                    },
                    d + 1,
                )?;
                let b = self.ap(tc, self.abs, &[s, q]);
                Ok(self.ap(tc, self.pi, &[a, b]))
            }
            Term::Level(l) => {
                let t = self.unlevel(tc, l)?;
                self.quote_term_d(tc, t, d + 1)
            }
            Term::Lit(l) => {
                let l = tc.st.terms.literal(l).into_owned();
                let q = self.quote_lit(tc, &l)?;
                Ok(self.ap(tc, self.lit, &[q]))
            }
            Term::Sort(s) => {
                let q = self.quote_sort(tc, s, d)?;
                Ok(self.ap(tc, self.sort, &[q]))
            }
            // `MetaV x es -> meta !@! quoteMeta currentModule x @@ quoteArgs vs`.
            Term::MetaV(x, _) => {
                let Some(ts) = Self::apply_args(tc, v) else {
                    return Err(TCErr::NotImplemented(
                        "quoting a meta with a projection elimination \
                         (allApplyElims, __IMPOSSIBLE__ upstream)",
                    ));
                };
                let m = Self::lit_term(tc, meta_literal(x));
                let mut qs = Vec::with_capacity(ts.len());
                for (i, a) in ts {
                    qs.push(self.quote_arg(tc, i, a, d)?);
                }
                let args = self.list(tc, qs);
                Ok(self.ap(tc, self.meta, &[m, args]))
            }
            Term::DontCare(u) => self.quote_term_d(tc, u, d + 1),
            Term::Dummy(..) => Err(TCErr::NotImplemented(
                "quoting a dummy term (__IMPOSSIBLE__ upstream)",
            )),
        }
    }
}

/// `unSpine` (`Syntax/Internal.hs`): turn every projection elimination into
/// an application of the projection, `x .f es` into `f (x) es`, the
/// projected value as a `defaultArg`.
///
/// ```haskell
/// unSpine' p v = case hasElims v of
///     Just (h, es) -> fromMaybe v $ loop h [] es
///     Nothing      -> v
///   where
///     loop h res es = case es of
///       []                   -> Nothing
///       Proj o f : es' | p o -> Just $ fromMaybe (Def f [Apply (defaultArg v)]) $
///                                 loop (Def f) [Apply (defaultArg v)] es'
///       e        : es'       -> loop h (e : res) es'
///       where v = h $ reverse res
/// ```
pub fn un_spine(tc: &mut Tc<'_>, v: TermId) -> TermId {
    #[derive(Clone, Copy)]
    enum Head {
        Var(u32),
        Def(QNameId),
        Meta(agda_syntax::common::MetaId),
    }
    let head = match tc.st.terms.view(v) {
        Term::Var(i, _) => Head::Var(i),
        Term::Def(f, _) => Head::Def(f),
        Term::MetaV(m, _) => Head::Meta(m),
        _ => return v,
    };
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    if !es.iter().any(|e| matches!(e, Elim::Proj(..))) {
        return v;
    }
    let build = |tc: &mut Tc<'_>, h: Head, es: &[Elim]| match h {
        Head::Var(i) => tc.st.terms.var(Tier::Scratch, i, es),
        Head::Def(f) => tc.st.terms.def(Tier::Scratch, f, es),
        Head::Meta(m) => tc.st.terms.meta_v(Tier::Scratch, m, es),
    };
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let mut h = head;
    let mut res: Vec<Elim> = Vec::new();
    for e in es {
        match e {
            Elim::Proj(_, f) => {
                let inner = build(tc, h, &res);
                h = Head::Def(f);
                res = vec![Elim::Apply(info, inner)];
            }
            e => res.push(e),
        }
    }
    build(tc, h, &res)
}

/// Does any metavariable occur in a position the quoting kit **reads**?
///
/// Upstream's `doQuoteTerm` postpones on `allMetasList et'`, which also
/// counts metas in the *sort annotations* of `Pi` domains and codomains.
/// `quoteType (El _ t) = quoteTerm t` never reads those annotations, so a meta
/// that occurs only there cannot change the reflected result whatever it is
/// later solved to: quoting now gives exactly what upstream gives after its
/// postponement resumes.  If the meta is never solved, it is still open in
/// this port's meta store and the end-of-module unsolved-metas check refuses
/// the module, as upstream's `[UnsolvedMetaVariables]` would.
///
/// Every position that *is* read is counted, including a `MetaS` in a `Sort`
/// term (quoted as `unknown` now, but something else once solved).
/// Iterative, with the same visited set `meta_vars::all_metas_in` uses.
pub fn has_metas_read_by_quote(tc: &Tc<'_>, root: TermId) -> bool {
    enum It {
        T(TermId),
        S(crate::syntax_internal::SortId),
        L(LevelId),
    }
    let mut seen: rustc_hash::FxHashSet<(u8, u32)> = rustc_hash::FxHashSet::default();
    let mut stack = vec![It::T(root)];
    while let Some(it) = stack.pop() {
        let key = match &it {
            It::T(t) => (0, t.raw()),
            It::S(s) => (1, s.raw()),
            It::L(l) => (2, l.raw()),
        };
        if !seen.insert(key) {
            continue;
        }
        match it {
            It::T(t) => {
                match tc.st.terms.term(t) {
                    Term::MetaV(..) => return true,
                    Term::Lam(_, b) => stack.push(It::T(b.body)),
                    Term::Pi(d, cod) => {
                        stack.push(It::T(tc.st.terms.dom(d).value));
                        stack.push(It::T(cod.body.term));
                    }
                    Term::Sort(s) => stack.push(It::S(s)),
                    Term::Level(l) => stack.push(It::L(l)),
                    Term::DontCare(u) => stack.push(It::T(u)),
                    Term::Lit(_) | Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::Dummy(..) => {}
                }
                for e in tc.st.terms.spine(t) {
                    match *e {
                        Elim::Apply(_, u) => stack.push(It::T(u)),
                        Elim::IApply(x, y, r) => {
                            stack.push(It::T(x));
                            stack.push(It::T(y));
                            stack.push(It::T(r));
                        }
                        Elim::Proj(..) => {}
                    }
                }
            }
            It::S(s) => match tc.st.terms.sort(s) {
                Sort::Univ(_, l) => stack.push(It::L(l)),
                Sort::MetaS(..) => return true,
                // Every other sort is quoted as a constant (`inf n` or
                // `unknown`), whatever is inside it.
                _ => {}
            },
            It::L(l) => {
                for p in tc.st.terms.level_plus(l) {
                    stack.push(It::T(p.atom));
                }
            }
        }
    }
    false
}

/// `quoteTerm :: Term -> TCM Term`.
pub fn quote_term(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    let kit = QuotingKit::new(tc)?;
    kit.quote_term(tc, v)
}

/// ``cl `apply` args``: `instance Apply Clause` (`Substitute.hs:403-510`).
///
/// "It is assumed that we only apply a clause to "parameters", i.e.
/// arguments introduced by lambda lifting.  The problem is that these aren't
/// necessarily the first elements of the clause telescope."  A parameter
/// pattern is a variable *anywhere* in the telescope, a dot pattern (the
/// parameter was refined by a later match) or a constructor pattern (an
/// eta-expanded record, #2550; or a data constructor, when a forced argument
/// made the parameter the binding occurrence, #5922).
///
/// ```haskell
/// apply cls@(Clause rl rf tel ps b t catchall recursive unreachable ell wm) args
///   | length args > length ps = __IMPOSSIBLE__
///   | otherwise = Clause rl rf tel' (applySubst rhoP $ drop (length args) ps)
///                        (applySubst rho b) (applySubst rho t) …
///   where
///     rargs = map'' unArg $ reverse args
///     rps   = reverse $ take' (length args) ps
///     n     = size tel
///     tel'  = newTel n tel rps rargs
///     rhoP  = mkSub dotP n rps rargs
///     rho   = mkSub id   n rps rargs
/// ```
///
/// `mkSub` and `newTel` walk the same list in the same order, so they are one
/// loop here, and `ρ = ρ′ ∘ σ` is applied step by step (`σ` first) instead of
/// being composed: the remaining patterns, the body and the type are
/// substituted once per instantiated variable.  The list is a stack whose top
/// is the *last* parameter (`reverse`).
///
/// A data constructor pattern whose head carries no `conFields`
/// (`defineProjections` is generated only under `--cubical-compatible` here,
/// see `rules::data_comp`) cannot be projected and is refused.
pub(crate) fn apply_clause(tc: &mut Tc<'_>, mut cl: Clause, args: &[TermId]) -> TCM<Clause> {
    use agda_syntax::common::{DataOrRecord, ProjOrigin};
    let k = args.len();
    if k > cl.named_pats.len() {
        // `| length args > length ps = __IMPOSSIBLE__`.
        return crate::monad::base::impossible();
    }
    if k == 0 {
        return Ok(cl);
    }
    let hole = || Pattern::ProjP(ProjOrigin::ProjSystem, QNameId(0));
    let all = std::mem::take(&mut cl.named_pats).into_vec();
    let mut rest: Vec<agda_syntax::common::NamedArg<DeBruijnPattern>> = all[k..].to_vec();
    // `zip rps rargs`, top of the stack first.
    let mut work: Vec<(DeBruijnPattern, TermId)> = all[..k]
        .iter()
        .zip(args)
        .map(|(p, &v)| (p.thing.thing.clone(), v))
        .collect();
    let mut tel = cl.tel.clone();
    let mut body = cl.body;
    let mut ty = cl.ty.take();
    while let Some((p, v)) = work.pop() {
        match p {
            // ```haskell
            // VarP _ (DBPatVar _ i) ->
            //   mkSub tm (n - 1) (substP i v' ps) vs `composeS` singletonS i (tm v')
            //   where v' = raise (n - 1) v
            // VarP _ (DBPatVar _ i) ->
            //   newTel (n - 1) (subTel (size tel - 1 - i) v tel) (substP i (raise (n - 1) v) ps) vs
            // ```
            // and the same for `IApplyP _ _ _ (DBPatVar _ i)`.
            Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => {
                let n = tel.len();
                let i = x.index as usize;
                if i >= n {
                    return crate::monad::base::impossible();
                }
                // `singletonS i v'`, `v' = raise (n - 1) v`: under `liftS i`
                // the term is raised by the `i` variables below it.
                let vr =
                    crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, (n - 1 - i) as u32, v);
                let sigma = {
                    let s = crate::substitute::cons_s(&mut tc.st.terms, vr, crate::substitute::id_s());
                    crate::substitute::lift_s(&mut tc.st.terms, i as u32, s)
                };
                let v1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, (n - 1) as u32, v);
                tel = sub_tel(tc, n - 1 - i, v, &tel);
                body = body.map(|b| {
                    crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, b)
                });
                if let Some(t) = ty.as_mut() {
                    let t0 = *t.un_arg();
                    *t = agda_syntax::common::Arg::new(
                        t.info.clone(),
                        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sigma, t0),
                    );
                }
                // `substP i v' = subst i (dotP v')`, on the patterns still to
                // be walked and (`rhoP`) on the ones that stay.
                for (q, _) in work.iter_mut() {
                    let q0 = std::mem::replace(q, hole());
                    *q = subst_dot_pattern(tc, i as u32, v1, sigma, q0)?;
                }
                for q in rest.iter_mut() {
                    let q0 = std::mem::replace(&mut q.thing.thing, hole());
                    q.thing.thing = subst_dot_pattern(tc, i as u32, v1, sigma, q0)?;
                }
            }
            // `DotP{} -> mkSub tm n ps vs`.
            Pattern::DotP(..) => {}
            // ```haskell
            // ConP c _ ps' -> (mkSub tm n $! (ps' ++! ps)) $! (projections c v ++! vs)
            // projections c v =
            //   [ relToDontCare ai $ case conDataRecord c of
            //       IsData     -> defApp f [] [Apply (Arg ai v)]
            //       IsRecord{} -> applyE v [Proj ProjSystem f]
            //   | Arg ai f <- conFields c ]
            // ```
            Pattern::ConP(c, _, qs) => {
                let ch = tc.st.terms.con_head(c).clone();
                if ch.fields.len() != qs.len() {
                    return Err(TCErr::NotImplemented(
                        "applying a clause whose parameter is a constructor pattern with no \
                         field projections (Substitute.hs Apply Clause, projections; \
                         defineProjections for a data constructor)",
                    ));
                }
                let mut projs = Vec::with_capacity(qs.len());
                for f in ch.fields.iter() {
                    let u = match ch.data_record {
                        DataOrRecord::IsData => {
                            let ai = tc.st.terms.intern_arg_info(f.info.clone());
                            def_app_one(tc, *f.un_arg(), ai, v)
                        }
                        DataOrRecord::IsRecord(_) => crate::substitute::apply_elims(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            v,
                            &[Elim::Proj(ProjOrigin::ProjSystem, *f.un_arg())],
                        ),
                    };
                    let u = if agda_syntax::common::is_irrelevant(&f.info) {
                        tc.st.terms.dont_care(Tier::Scratch, u)
                    } else {
                        u
                    };
                    projs.push(u);
                }
                // `ps' ++ ps`: the first field is walked next.
                for (q, u) in qs.into_vec().into_iter().zip(projs).rev() {
                    work.push((q.thing.thing, u));
                }
            }
            // `DefP{} -> __IMPOSSIBLE__`, `LitP{}`, `ProjP{}`.
            Pattern::DefP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {
                return crate::monad::base::impossible();
            }
        }
    }
    cl.named_pats = rest.into_boxed_slice();
    cl.tel = tel;
    cl.body = body;
    cl.ty = ty;
    Ok(cl)
}

/// `defApp f [] [Apply (Arg ai v)]` (`Substitute.hs:220-223`): `Def f [v]`
/// with a top projection redex contracted (`canProject`).
fn def_app_one(tc: &mut Tc<'_>, f: QNameId, ai: ArgInfoId, v: TermId) -> TermId {
    crate::substitute::def_app(&mut tc.st.terms, Tier::Scratch, f, &[Elim::Apply(ai, v)])
}

/// `subTel i v (Δ₁ (xᵢ : A) Δ₂) = Δ₁ Δ₂[xᵢ = v]` (`Substitute.hs:507-510`),
/// `i` counted from the front; `v` lives outside the telescope.
fn sub_tel(tc: &mut Tc<'_>, i: usize, v: TermId, tel: &Telescope) -> Telescope {
    let mut out = Vec::with_capacity(tel.len() - 1);
    out.extend(tel.entries[..i].iter().cloned());
    // `subTel (i - 1) (raise 1 v)`: `v` raised over Δ₁.
    let v0 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, i as u32, v);
    let s0 = crate::substitute::cons_s(&mut tc.st.terms, v0, crate::substitute::id_s());
    for (j, e) in tel.entries[i + 1..].iter().enumerate() {
        let s = crate::substitute::lift_s(&mut tc.st.terms, j as u32, s0);
        let dom = crate::substitute::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, s, e.dom);
        out.push(crate::syntax_internal::TeleEntry { name: e.name, dom });
    }
    crate::syntax_internal::Tele { entries: out }
}

/// `subst i (dotP v')` on a pattern (`instance Subst DeBruijnPattern`,
/// `Substitute.hs:1359-1382`, at `singletonS i (dotP v')`); `sigma` is the
/// same substitution on terms, `singletonS i v'`.
///
/// A variable keeps its name and `PatternInfo` (`useName`, `usePatternInfo`:
/// `deBruijnVar` is `PatOSystem`), and so does the dot pattern that replaces
/// variable `i`.  Recursion follows the pattern's own tree.
fn subst_dot_pattern(
    tc: &mut Tc<'_>,
    i: u32,
    v1: TermId,
    sigma: crate::syntax_internal::SubstId,
    p: DeBruijnPattern,
) -> TCM<DeBruijnPattern> {
    use agda_syntax::common::ProjOrigin;
    let tm = |tc: &mut Tc<'_>, u: TermId| {
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, u)
    };
    let hole = || Pattern::ProjP(ProjOrigin::ProjSystem, QNameId(0));
    Ok(match p {
        Pattern::VarP(o, mut x) => {
            if x.index == i {
                Pattern::DotP(o, v1)
            } else {
                if x.index > i {
                    x.index -= 1;
                }
                Pattern::VarP(o, x)
            }
        }
        Pattern::DotP(o, u) => Pattern::DotP(o, tm(tc, u)),
        Pattern::LitP(o, l) => Pattern::LitP(o, l),
        Pattern::ProjP(o, d) => Pattern::ProjP(o, d),
        Pattern::IApplyP(o, t, u, mut x) => {
            if x.index == i {
                // `_ -> __IMPOSSIBLE__`: the variable of a path pattern must
                // stay a variable.
                return crate::monad::base::impossible();
            }
            if x.index > i {
                x.index -= 1;
            }
            Pattern::IApplyP(o, tm(tc, t), tm(tc, u), x)
        }
        Pattern::DefP(o, d, ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for mut q in ps.into_vec() {
                let q0 = std::mem::replace(&mut q.thing.thing, hole());
                q.thing.thing = subst_dot_pattern(tc, i, v1, sigma, q0)?;
                out.push(q);
            }
            Pattern::DefP(o, d, out.into_boxed_slice())
        }
        Pattern::ConP(c, ci, ps) => {
            let mut ci = *ci;
            if let Some(t) = ci.ty.take() {
                let ty =
                    crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sigma, t.thing);
                ci.ty = Some(agda_syntax::common::Arg::new(t.info, ty));
            }
            let mut out = Vec::with_capacity(ps.len());
            for mut q in ps.into_vec() {
                let q0 = std::mem::replace(&mut q.thing.thing, hole());
                q.thing.thing = subst_dot_pattern(tc, i, v1, sigma, q0)?;
                out.push(q);
            }
            Pattern::ConP(c, Box::new(ci), out.into_boxed_slice())
        }
    })
}

/// `getConstInfo x`, **mode-sensitive** (`opacity::get_const_info`): an
/// abstract or opaque definition seen from outside its block is its
/// `AbstractDefn` form, exactly what upstream's kit sees.  `SigAbstract` (a
/// hidden constructor) and an undecoded slot are refusals.
pub(crate) fn const_info_visible(tc: &Tc<'_>, x: QNameId) -> TCM<Definition> {
    let Some(d) = tc.st.def_id(x) else {
        return Err(TCErr::NotImplemented("reflection: a name with no definition"));
    };
    match crate::opacity::get_const_info(tc.st, &tc.env, d) {
        Some(Ok(def)) => Ok(def.into_owned()),
        Some(Err(_)) => Err(TCErr::NotImplemented(
            "reflection: a name whose definition is not visible here (SigAbstract)",
        )),
        None => Err(TCErr::NotImplemented("reflection: an undecoded definition")),
    }
}

/// `quoteMeta m x = Lit (LitMeta m x)`, with `m` the current top-level module.
///
/// `agda-tc` does not know the top-level module's *name*, only the
/// `ModuleNameHash` its metas carry, so the name is a placeholder whose hash
/// is the meta's own.  That is enough for everything a `LitMeta` is used for
/// here: `Eq Literal` compares the payload, so two quotations of one meta are
/// equal and of two metas are not; the `StaleMeta` check is moot because a
/// `LitMeta` is never serialised; and the primitives that would *print* or
/// *order* one (`primShowMeta`, `primMetaLess`, `primMetaToNat`) refuse.
pub fn meta_literal(x: agda_syntax::common::MetaId) -> Literal {
    use agda_syntax::top_level_module_name::TopLevelModuleName;
    Literal::LitMeta(Box::new(agda_syntax::literal::LitMetaPayload {
        module_name: TopLevelModuleName {
            range: agda_syntax::position::Range::None,
            id: x.module,
            parts: agda_utils::List1::singleton(agda_utils::intern("_")),
            inferred: true,
        },
        meta: x,
    }))
}

/// Does any `VarP` in `ps` (at any depth) carry `PatOAbsurd`?
fn has_absurd_origin(tc: &Tc<'_>, ps: &[agda_syntax::common::NamedArg<DeBruijnPattern>]) -> bool {
    let mut work: Vec<&DeBruijnPattern> = ps.iter().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::VarP(i, _) if tc.st.terms.pattern_info(*i).origin == PatOrigin::PatOAbsurd => {
                return true;
            }
            Pattern::ConP(_, _, qs) => work.extend(qs.iter().map(|q| &q.thing.thing)),
            _ => {}
        }
    }
    false
}

/// Whether the `Defn` is one this port can quote by name at all.  Kept for the
/// `getDefinition` primitive; see `quoteDefn` there.
#[must_use]
pub fn is_quotable_defn(d: &Defn) -> bool {
    !matches!(d, Defn::GeneralizableVar { .. })
}
