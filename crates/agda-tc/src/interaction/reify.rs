//! Mirrors `Agda.Syntax.Translation.InternalToAbstract`: `reify`, internal
//! syntax back to abstract syntax, for printing.
//!
//! # What is ported, and what refuses
//!
//! The `Reify Term`/`Type`/`Sort`/`Level`/`Abs`/`Arg`/`Elim` instances, i.e.
//! everything a goal type is made of, following `reifyTerm`
//! (`InternalToAbstract.hs:476`) case by case.  What is not ported raises
//! [`TCErr::NotImplemented`], which the caller turns into "cannot say": a goal
//! printed differently from `agda` is a wrong answer, a missing one is not.
//!
//! * **Display forms** (`reifyDisplayForm`).  This port records none, so a
//!   name upstream *would* have one for prints differently.  Those are exactly
//!   the copies made by a module application (`defCopy`), the iliary
//!   functions of `with` (`funWith`), and anything with a recorded `defDisplay`;
//!   reifying any of them refuses.
//! * Extended and absurd lambdas (`reifyExtLam`, the `isAbsurdLambdaName`
//!   branch), `Partial` types (`mkPartial`), `record … where` constructor
//!   origins, tactic attributes,
//!   and named `ConversionFail` arguments (`nameElims`).
//!
//! # Deviation from the Haskell original
//!
//! * The monad is a [`Reifier`]: the type checker handle plus the names of
//!   the context being printed in, which upstream reads off `envContext`
//!   (`nameOfBV'`).  Binders push onto it as `addContext` would.
//! * Recursion is bounded ([`MAX_DEPTH`]) and refuses past the bound, as
//!   `crate::reflection`'s quoter does; printing is not on a path where a deep
//!   term can be turned away without consequence for a verdict.

use agda_syntax::abstract_syntax::{self as a, expr, name::NameIdSupply};
use agda_syntax::common::{
    default_arg_info, Arg, ArgInfo, Hiding, MetaId, NamedArg, Origin, ProjOrigin, WithOrigin,
};
use agda_syntax::info::{default_app_info_, expr_no_range, MetaInfo};
use agda_syntax::literal::Literal;
use agda_syntax::position::Range;
use agda_syntax::scope::base::ScopeInfo;
use agda_utils::List1;

use crate::monad::base::{TCErr, Tc, TCM};
use crate::monad::builtin::{get_builtin_name, infallible_sort_kit};
use crate::syntax_internal::UnivSize;
use crate::monad::state::Defn;
use crate::syntax_internal::{
    Abs, AbsKind, DomId, Elim, QNameId, Sort, SortId, Term, TermId, Tier, Type,
};
use agda_syntax::builtin::BuiltinId;

/// How deep [`Reifier`] recurses before it refuses.
pub const MAX_DEPTH: u32 = 400;

/// The printing options `reify` reads (`showImplicitArguments`,
/// `optShowIrrelevant`, `optPostfixProjections`, `showGeneralizedArguments`,
/// `showIdentitySubstitutions`).  Upstream reads them from the pragma
/// options; this crate's [`crate::monad::options::PragmaOptions`] does not
/// carry the printing flags, so the caller supplies them.
#[derive(Clone, Copy, Debug)]
pub struct PrintOptions {
    pub show_implicit: bool,
    pub show_irrelevant: bool,
    pub postfix_projections: bool,
    pub show_generalized: bool,
    pub show_identity_substitutions: bool,
    pub print_pattern_synonyms: bool,
    pub unicode: bool,
    /// `optKeepPatternVariables` (`--keep-pattern-variables`, on by default).
    pub keep_pattern_variables: bool,
    /// `optHiddenArgumentPuns` (`--hidden-argument-puns`).
    pub hidden_argument_puns: bool,
}

impl Default for PrintOptions {
    /// Upstream's defaults (`Options/Types.hs`): `--show-implicit` off,
    /// `--show-irrelevant` off, `--postfix-projections` on,
    /// `--show-generalized` on, identity substitutions hidden, pattern
    /// synonyms folded, Unicode on.
    fn default() -> PrintOptions {
        PrintOptions {
            show_implicit: false,
            show_irrelevant: false,
            postfix_projections: true,
            show_generalized: true,
            show_identity_substitutions: false,
            print_pattern_synonyms: true,
            unicode: true,
            keep_pattern_variables: true,
            hidden_argument_puns: false,
        }
    }
}

/// The reification monad: the checker, plus the context names.
pub struct Reifier<'r, 's> {
    pub tc: &'r mut Tc<'s>,
    /// `envContext`'s names, **outermost first**; de Bruijn index `i` is
    /// `ctx[len - 1 - i]`.
    pub ctx: Vec<a::Name>,
    pub opts: PrintOptions,
    /// `MonadFresh NameId`.
    pub supply: NameIdSupply,
    /// The scope being printed in, for `reifyDef`'s `inverseScopeLookupName`.
    pub scope: std::rc::Rc<ScopeInfo>,
    /// `isInteractionMeta`, precomputed.
    pub interaction_of: rustc_hash::FxHashMap<MetaId, agda_syntax::common::InteractionId>,
    /// How many context entries are module parameters (`getDefFreeVars`'
    /// `size <$> lookupSection m0` half), from the caller.
    pub module_free_vars: Box<dyn Fn(&mut Tc<'_>, QNameId) -> usize + 's>,
    /// The length of the context the printed term lives in *at the top*,
    /// i.e. before any binder this reifier pushed.  `dropIdentitySubs` needs
    /// to know how far a meta's own context is below it.
    pub base_ctx_len: usize,
    /// `eCurrentCheckpoint` of the environment the printing started in: the
    /// printed goal's own creation checkpoint (`withMetaInfo`).
    pub base_checkpoint: crate::monad::context::CheckpointId,
    /// `DisplaySites::display_origins`: a name from one of these modules may
    /// have a display form this port does not have, and refuses.
    pub display_origins: Vec<agda_syntax::abstract_syntax::name::ModuleName>,
    /// `eLetBindings`' user-written bindings, for `tryReifyAsLetBinding`
    /// (`eFoldLetBindings` is on by default): each value in the context at
    /// the top (`base_ctx_len`), with the name it folds to, in `Map.toAscList`
    /// order.
    pub let_folds: Vec<(TermId, a::Name)>,
    /// `ePrintMetasBare` (`Cmd_make_case`): a meta prints as `?` (a
    /// non-interaction one, which upstream turns into a fresh interaction
    /// point) or `_` (an interaction one), with no eliminations.
    pub metas_bare: bool,
    /// Under `metas_bare`, whether a non-interaction meta becomes a fresh
    /// interaction point (`registerInteractionPoint False noRange Nothing;
    /// connectInteractionPoint ii x`, `InternalToAbstract.hs:214-217`), as
    /// upstream does wherever `ePrintMetasBare` is set.  Only the callers
    /// that keep the points (`Cmd_solveOne`/`Cmd_solveAll`, an elaborated
    /// give) ask for it; `Cmd_make_case` and the helper-function type print
    /// such a meta as `?` without registering it.
    pub register_bare_metas: bool,
    /// `ePrintingPatternLambdas`: the extended lambdas whose clauses are
    /// being printed (#3004).
    pub printing_pattern_lambdas: Vec<QNameId>,
    /// `ePrintDomainFreePi` (`metaHelperType`): a `Pi` whose domain is
    /// closed and whose variable is used prints without the domain.
    pub domain_free_pi: bool,
    /// How many binders named `_` (`Abs "_"`, a dependent `λ` or `Pi`)
    /// were reified, i.e. are printed.  Error printing refuses when there
    /// is one (see `error_pretty::reify_at`).
    pub underscore_binders: u32,
}

impl Reifier<'_, '_> {
    /// `reifyDisplayForm x es fallback`: the first display form of `x` that
    /// matches `x es` and whose right-hand side is well scoped, reified
    /// (`reify (DTerm v) = reifyTerm False v`).  `None` falls back.
    fn reify_display_form(&mut self, x: QNameId, es: &[Elim], d: u32) -> TCM<Option<a::Expr>> {
        self.check_display_failed(x)?;
        // `displayForm x es`: "Use only the display forms that can be opened
        // in the current context" (`DisplayForm.hs:81`): the printed goal's
        // own checkpoint extended by one `raiseS 1` per binder this reifier
        // went under.
        let under = (self.ctx.len().saturating_sub(self.base_ctx_len)) as u32;
        let forms = super::display_form::get_display_forms(self.tc, x, self.base_checkpoint, under);
        if forms.is_empty() {
            return Ok(None);
        }
        // "Return the first display form that matches", and is well scoped.
        // Among the forms of `DisplayRank::Imported` the order is the one the
        // interfaces were merged in, which this port does not reproduce: if
        // two such modules' first matches differ, either may be upstream's.
        let mut chosen: Option<(super::display_form::DisplayRank, _, usize, TermId, Vec<Elim>)> = None;
        let mut tried: Vec<agda_syntax::top_level_module_name::ModuleNameHash> = Vec::new();
        for df in forms {
            if let Some((rank, origin, _, _, _)) = &chosen {
                if *rank != super::display_form::DisplayRank::Imported
                    || df.rank != super::display_form::DisplayRank::Imported
                    || df.origin == *origin
                    || tried.contains(&df.origin)
                {
                    continue;
                }
            }
            let Some((t, rest)) = self.match_well_scoped(&df.form, es)? else {
                continue;
            };
            match &chosen {
                None => chosen = Some((df.rank, df.origin, df.form.pats.len(), t, rest)),
                Some((_, _, npats, t0, _)) => {
                    tried.push(df.origin);
                    if *npats != df.form.pats.len()
                        || !crate::conversion::syn_eq::syntactic_equal(self.tc, *t0, t)?
                    {
                        return Err(ni(
                            "reifying a name two imported modules gave matching display forms \
                             (the order of stImportedDisplayForms is not reproduced)",
                        ));
                    }
                }
            }
        }
        let Some((_, _, _, t, rest)) = chosen else { return Ok(None) };
        // `reify (DTerm' v es) = elims ==<< (reifyTerm False v, reify es)`.
        let e = self.reify_term(false, t, d + 1)?;
        Ok(Some(self.elims(e, &rest, d)?))
    }

    /// `matchDisplayForm df es`, kept only if `wellScoped`: the
    /// instantiated right-hand side and the left-over eliminations.
    fn match_well_scoped(
        &mut self,
        df: &crate::monad::state::LocalDisplayForm,
        es: &[Elim],
    ) -> TCM<Option<(TermId, Vec<Elim>)>> {
        let Some((t, rest)) = super::display_form::match_display_form(self.tc, df, es)? else {
            return Ok(None);
        };
        // `wellScoped scope (Display _ _ d)`: every name of the form's own
        // right-hand side is in scope.
        let mut names: Vec<QNameId> = Vec::new();
        let mut work = vec![(df.rhs, 0u32)];
        while let Some((u, k)) = work.pop() {
            if k > MAX_DEPTH {
                return Err(ni("a display form nested deeper than the printer's bound"));
            }
            match self.tc.st.terms.view(u) {
                Term::Def(q, _) => names.push(q),
                Term::Con(c, _, _) => names.push(self.tc.st.terms.con_head(c).name),
                _ => {}
            }
            for e in self.tc.st.terms.spine(u).to_vec() {
                if let Elim::Apply(_, v) = e {
                    work.push((v, k + 1));
                }
            }
        }
        let scoped = names.iter().all(|q| {
            let qn = self.tc.st.terms.qname(*q).clone();
            !self
                .scope
                .inverse_scope_lookup_name_(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &qn)
                .is_empty()
        });
        Ok(scoped.then_some((t, rest)))
    }

    /// Is `x` the head of a `DISPLAY` pragma whose form this port could not
    /// build (`PragmaDisplayForms::failed`)?  `agda` may print a term headed
    /// by it through that form, so it is not printed at all.
    fn check_display_failed(&self, x: QNameId) -> TCM<()> {
        if self.tc.st.pragma_display.failed.contains(&x) {
            return Err(ni(
                "reifying a name with a DISPLAY pragma whose display form this build could not make",
            ));
        }
        Ok(())
    }

    /// Could `reifyDisplayForm` rewrite a term headed by `q`?  See
    /// [`Reifier::display_origins`].
    fn check_display_origin(&self, q: &agda_syntax::abstract_syntax::QName) -> TCM<()> {
        if self
            .display_origins
            .iter()
            .any(|m| m.is_le_parent_module_of(&q.module_name))
        {
            return Err(ni(
                "reifying a name a module application gave a display form (addDisplayForms is not ported)",
            ));
        }
        Ok(())
    }
}

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// `unnamed`, at the standard name type.
fn unnamed<A>(x: A) -> agda_syntax::common::Named_<A> {
    agda_syntax::common::unnamed(x)
}

impl<'r, 's> Reifier<'r, 's> {
    fn depth(&self, d: u32) -> TCM<()> {
        if d < MAX_DEPTH {
            Ok(())
        } else {
            Err(ni("reifying a term nested deeper than the printer's bound"))
        }
    }

    /// `freshName_ s`.
    pub fn fresh_name(&mut self, s: &str) -> a::Name {
        self.supply.fresh_name(Range::None, s)
    }

    /// `nameOfBV' n`.
    fn name_of_bv(&self, n: u32) -> Option<a::Name> {
        let len = self.ctx.len();
        (n as usize).checked_add(1).and_then(|k| len.checked_sub(k)).map(|i| self.ctx[i].clone())
    }

    fn arg_info(&self, id: crate::syntax_internal::ArgInfoId) -> ArgInfo {
        self.tc.st.terms.arg_info(id).clone()
    }

    /* ------------------------------------------------------------------ */
    /* Types, sorts and levels                                            */
    /* ------------------------------------------------------------------ */

    /// `instance Reify I.Type`: `reify (El _ t) = reify t`.
    pub fn reify_type(&mut self, t: Type, d: u32) -> TCM<a::Expr> {
        self.reify_term(true, t.term, d)
    }

    /// `instance Reify Sort` (`InternalToAbstract.hs:1549`).
    pub fn reify_sort(&mut self, s: SortId, d: u32) -> TCM<a::Expr> {
        self.depth(d)?;
        // `instantiateFull s`, through the sort's term (`instantiateFull` on a
        // `Term::Sort` is exactly `instantiateFull` on the sort).
        let st = self.tc.st.terms.sort_term(Tier::Scratch, s);
        let st = crate::meta_vars::instantiate_full::instantiate_full(self.tc, st)?;
        let s = match self.tc.st.terms.view(st) {
            Term::Sort(s) => s,
            _ => return Err(ni("instantiateFull of a sort was not a sort")),
        };
        let kit = infallible_sort_kit(&*self.tc)
            .ok_or_else(|| ni("reifying a sort before the primitive sorts are bound"))?;
        let q = |me: &Self, x: QNameId| me.tc.st.terms.qname(x).clone();
        match self.tc.st.terms.view_sort(s) {
            Sort::Univ(u, l) => {
                let lv = self.tc.st.terms.level(l);
                let name = q(self, kit.name_of_univ(UnivSize::USmall, u));
                if self.tc.st.terms.level_plus(l).is_empty() {
                    let n = lv.constant;
                    Ok(a::Expr::def_(
                        name,
                        if n == 0 {
                            a::Suffix::NoSuffix
                        } else {
                            a::Suffix::Suffix(i64::from(n))
                        },
                    ))
                } else {
                    let e = self.reify_level(l, d + 1)?;
                    Ok(app(a::Expr::def(name), default_named(e)))
                }
            }
            Sort::Inf(u, n) => {
                let name = q(self, kit.name_of_univ(UnivSize::ULarge, u));
                Ok(a::Expr::def_(
                    name,
                    if n == 0 {
                        a::Suffix::NoSuffix
                    } else {
                        a::Suffix::Suffix(i64::from(n))
                    },
                ))
            }
            Sort::SizeUniv => self.builtin_def(BuiltinId::BuiltinSizeUniv),
            Sort::LevelUniv => self.builtin_def(BuiltinId::BuiltinLevelUniv),
            Sort::IntervalUniv => self.builtin_def(BuiltinId::BuiltinIntervalUniv),
            // `lockU <- fromMaybe __IMPOSSIBLE__ <$> getName' builtinLockUniv`
            // (`InternalToAbstract.hs:1568`): `builtinLockUniv` is the
            // primitive `primLockUniv`, whose declared name is printed.
            Sort::LockUniv => {
                let x = crate::monad::builtin::get_primitive_name(
                    &*self.tc,
                    agda_syntax::builtin::PrimitiveId::PrimLockUniv,
                )
                .ok_or_else(|| ni("reifying LockUniv with primLockUniv unbound"))?;
                Ok(a::Expr::def(self.tc.st.terms.qname(x).clone()))
            }
            // The three `-- TODO: hack` cases upstream: a fresh *variable*
            // named after the sort constructor, applied.
            Sort::FunSort(s1, s2) => {
                let f = a::Expr::Var(Box::new(self.fresh_name("funSort")));
                let e1 = self.reify_sort(s1, d + 1)?;
                let e2 = self.reify_sort(s2, d + 1)?;
                Ok(app(app(f, default_named(e1)), default_named(e2)))
            }
            Sort::UnivSort(s1) => {
                let f = a::Expr::Var(Box::new(self.fresh_name("univSort")));
                let e = self.reify_sort(s1, d + 1)?;
                Ok(app(f, default_named(e)))
            }
            Sort::PiSort(..) => Err(ni("reifying a piSort")),
            Sort::MetaS(x, es) => {
                let es = self.tc.st.terms.elims(Tier::of(s.raw()), es).to_vec();
                let v = self.tc.st.terms.meta_v(Tier::Scratch, x, &es);
                self.reify_term(true, v, d + 1)
            }
            Sort::DefS(f, es) => {
                let es = self.tc.st.terms.elims(Tier::of(s.raw()), es).to_vec();
                let v = self.tc.st.terms.def(Tier::Scratch, f, &es);
                self.reify_term(true, v, d + 1)
            }
            Sort::DummyS(_) => Err(ni("reifying a dummy sort")),
        }
    }

    /// Does the application `v` have an `Apply` argument that is not
    /// `DontCare` where upstream's would be (its domain lives in `Prop`), or
    /// where this cannot be told (a variable head, a projection-like head, a
    /// domain sort that is not a closed universe, a type that is not
    /// syntactically a `Pi` that far)?  Read off the head's signature type,
    /// structurally: only the domains' stored sorts are looked at.
    fn unwrapped_prop_arg(&self, v: TermId) -> bool {
        use crate::syntax_internal::{Elim, Univ};
        let terms = &self.tc.st.terms;
        let (head_ty, skip, es) = match terms.term(v) {
            Term::Var(_, es) => {
                let es = terms.elims(Tier::of(v.raw()), es);
                return es.iter().any(|e| match e {
                    Elim::Apply(_, u) => !matches!(terms.term(*u), Term::DontCare(_)),
                    _ => false,
                });
            }
            Term::Def(f, es) => {
                let Some(def) = self.tc.st.def_id(f).and_then(|i| self.tc.st.definition(i)) else {
                    return true;
                };
                if let Defn::Function(fd) = &def.the_def {
                    if fd.projection.is_some() {
                        // Projection-like: some parameters are dropped from
                        // the spine; do not line the arguments up.
                        let es = terms.elims(Tier::of(v.raw()), es);
                        return es.iter().any(|e| match e {
                            Elim::Apply(_, u) => !matches!(terms.term(*u), Term::DontCare(_)),
                            _ => false,
                        });
                    }
                }
                (def.ty.get().term, 0u32, terms.elims(Tier::of(v.raw()), es))
            }
            Term::Con(c, _, es) => {
                let name = terms.con_head(c).name;
                let Some(def) = self.tc.st.def_id(name).and_then(|i| self.tc.st.definition(i)) else {
                    return true;
                };
                let Defn::Constructor(cd) = &def.the_def else {
                    return true;
                };
                (def.ty.get().term, cd.n_pars, terms.elims(Tier::of(v.raw()), es))
            }
            _ => return false,
        };
        let mut ty = head_ty;
        let mut skip = skip;
        let mut lined_up = true;
        for e in es.iter() {
            let Elim::Apply(_, u) = e else {
                // A projection or path application: the type no longer
                // lines up; every later argument must be `DontCare`.
                lined_up = false;
                continue;
            };
            if !lined_up {
                if !matches!(terms.term(*u), Term::DontCare(_)) {
                    return true;
                }
                continue;
            }
            // Constructor parameters are not in the spine.
            while skip > 0 {
                match terms.term(ty) {
                    Term::Pi(_, cod) => ty = cod.body.term,
                    _ => return true,
                }
                skip -= 1;
            }
            let Term::Pi(dom, cod) = terms.term(ty) else {
                return !matches!(terms.term(*u), Term::DontCare(_));
            };
            if !matches!(terms.term(*u), Term::DontCare(_)) {
                let d = terms.dom(dom);
                match d.sort.map(|s| terms.sort(s)) {
                    Some(Sort::Univ(Univ::UType | Univ::USSet, _))
                    | Some(Sort::Inf(Univ::UType | Univ::USSet, _))
                    | Some(Sort::LevelUniv | Sort::SizeUniv | Sort::IntervalUniv | Sort::LockUniv) => {}
                    _ => return true,
                }
            }
            ty = cod.body.term;
        }
        false
    }

    fn builtin_def(&mut self, b: BuiltinId) -> TCM<a::Expr> {
        let x = get_builtin_name(&*self.tc, b)
            .ok_or_else(|| ni("reifying a sort whose builtin is unbound"))?;
        Ok(a::Expr::def(self.tc.st.terms.qname(x).clone()))
    }

    /// `instance Reify Level`: `reify =<< reallyUnLevelView l`.
    ///
    /// `unLevelView`: `Max 0 []` is `lzero`, `Max n []` is `lsuc^n lzero`,
    /// `Max 0 [a]` is the atom, and otherwise the summands — with the
    /// constant first when it is not zero — folded with `_⊔_` from the left.
    pub fn reify_level(&mut self, l: crate::syntax_internal::LevelId, d: u32) -> TCM<a::Expr> {
        self.depth(d)?;
        let Some(kit) = crate::monad::builtin::builtin_level_kit(&*self.tc) else {
            // `haveLevels` false: upstream prints a fresh garbage variable.
            return Ok(a::Expr::Var(Box::new(
                self.fresh_name(".#Lacking_Level_Builtins#"),
            )));
        };
        let lv = self.tc.st.terms.level(l);
        let plus: Vec<_> = self.tc.st.terms.level_plus(l).to_vec();
        let info = self.tc.st.terms.intern_arg_info(default_arg_info());
        let terms = &mut self.tc.st.terms;
        let iterate_suc = |terms: &mut crate::syntax_internal::Terms, n: u32, mut v: TermId| {
            for _ in 0..n {
                v = terms.def(Tier::Scratch, kit.suc_name, &[Elim::Apply(info, v)]);
            }
            v
        };
        let zero = terms.def(Tier::Scratch, kit.zero_name, &[]);
        let v = if plus.is_empty() {
            iterate_suc(terms, lv.constant, zero)
        } else if lv.constant == 0 && plus.len() == 1 {
            iterate_suc(terms, plus[0].n, plus[0].atom)
        } else {
            let mut parts: Vec<TermId> = Vec::new();
            if lv.constant > 0 {
                parts.push(iterate_suc(terms, lv.constant, zero));
            }
            for p in &plus {
                parts.push(iterate_suc(terms, p.n, p.atom));
            }
            let mut acc = parts[0];
            for p in &parts[1..] {
                acc = terms.def(
                    Tier::Scratch,
                    kit.max_name,
                    &[Elim::Apply(info, acc), Elim::Apply(info, *p)],
                );
            }
            acc
        };
        self.reify_term(true, v, d + 1)
    }

    /* ------------------------------------------------------------------ */
    /* Binders                                                             */
    /* ------------------------------------------------------------------ */

    /// `instance Reify (Abs i)`, with the body's reification as `k`, which
    /// runs with the bound name pushed onto the context (`addContext x`).
    ///
    /// `NoAbs` adds nothing to the context: its body lives outside.
    fn reify_abs<R>(
        &mut self,
        name: agda_utils::Symbol,
        kind: AbsKind,
        free0: bool,
        k: impl FnOnce(&mut Self) -> TCM<R>,
    ) -> TCM<(a::Name, R)> {
        let s = agda_utils::resolve(name).to_string();
        match kind {
            AbsKind::NoAbs => {
                let x = self.fresh_name(&s);
                let r = k(self)?;
                Ok((x, r))
            }
            AbsKind::Abs => {
                if s == "_" {
                    self.underscore_binders += 1;
                }
                // "If the bound variable is free in the body, then the name
                // "_" is replaced by "z"."
                let s = if s == "_" && free0 { "z".to_owned() } else { s };
                let mut x = self.fresh_name(&s);
                // `C.setNotInScope <$> freshName_ s`.
                x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
                self.ctx.push(x.clone());
                let r = k(self);
                self.ctx.pop();
                Ok((x, r?))
            }
        }
    }

    /* ------------------------------------------------------------------ */
    /* Terms                                                               */
    /* ------------------------------------------------------------------ */

    /// `reifyTerm expandAnonDefs v0` (`InternalToAbstract.hs:476`).
    pub fn reify_term(&mut self, expand_anon_defs: bool, v0: TermId, d: u32) -> TCM<a::Expr> {
        self.depth(d)?;
        // `tryReifyAsLetBinding v0`: the first binding whose value is
        // syntactically `v0` (`checkSyntacticEquality`), as its name.
        if !self.let_folds.is_empty() {
            let k = self.ctx.len().saturating_sub(self.base_ctx_len) as u32;
            for i in 0..self.let_folds.len() {
                let (body, name) = self.let_folds[i].clone();
                let body = crate::substitute::raise(&mut self.tc.st.terms, Tier::Scratch, k, body);
                if crate::conversion::syn_eq::syntactic_equal(self.tc, v0, body)? {
                    return Ok(a::Expr::Var(Box::new(name)));
                }
            }
        }
        let v = crate::reduce::instantiate(self.tc, v0)?;
        // `I.MetaV x _ | metasBare -> return $ I.MetaV x []` (Jesper
        // 2018-11-02: drop all meta eliminations).
        let v = match self.tc.st.terms.view(v) {
            Term::MetaV(x, _) if self.metas_bare => self.tc.st.terms.meta_v(Tier::Scratch, x, &[]),
            _ => v,
        };
        // `unSpine' prefixize v`: with `--postfix-projections` (the default)
        // only a projection the user wrote *prefix* is turned into a head.
        // `isOperator name` and `hasDisplay name` also prefixize.
        // "Hack to print generalized field projections with nicer names.
        // Should only show up in errors. Check the spined form!"
        // (`InternalToAbstract.hs:512`):
        //
        // ```haskell
        // _ | I.Var n (I.Proj _ p : es) <- v,
        //     Just name <- getGeneralizedFieldName p -> do
        //   let fakeName = (qnameName p) {nameConcrete = C.simpleName name}
        //   elims (A.Var fakeName) =<< reify es
        // ```
        if let Term::Var(_, es) = self.tc.st.terms.view(v) {
            let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
            if let Some(&Elim::Proj(_, p)) = es.first() {
                let qn = self.tc.st.terms.qname(p);
                let s = qn.name.concrete.to_string();
                if let Some(name) = crate::generalize::get_generalized_field_name(&s) {
                    let mut fake = qn.name.clone();
                    fake.concrete = agda_syntax::concrete::name::simple_name(name);
                    return self.elims(a::Expr::Var(Box::new(fake)), &es[1..], d);
                }
            }
        }
        let v = self.un_spine(v);
        // Upstream's `checkExpr'` wraps every term it elaborates at a type
        // in `Prop` in `DontCare` (`irrelevantIfProp`, `Rules/Term.hs:1514`,
        // ported in `rules::term::check_expr_cmp_body`), and `reifyTerm
        // (DontCare v)` prints `_` unless `--show-irrelevant`
        // (`InternalToAbstract.hs:723`): `test/interaction/Issue3337`'s `λ x
        // → box _`.  A term this port builds by another route (eta
        // expansion, unification, a with-abstraction) might carry a `Prop`
        // argument unwrapped where upstream's is wrapped; under `--prop` an
        // application with such an argument is refused (see
        // [`Reifier::unwrapped_prop_arg`]).
        if !self.opts.show_irrelevant
            && self.tc.st.pragma_options().prop
            && self.unwrapped_prop_arg(v)
        {
            return Err(TCErr::NotImplemented(
                "printing an application under --prop with an argument of a Prop type \
                 (or of a sort not known here) that is not DontCare (checkExpr's \
                 irrelevantIfProp, Rules/Term.hs:1514, would have made it print as _)",
            ));
        }
        match self.tc.st.terms.view(v) {
            Term::Var(n, es) => {
                let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                let x = match self.name_of_bv(n) {
                    Some(x) => x,
                    None => self.fresh_name(&format!("@{n}")),
                };
                let head = a::Expr::Var(Box::new(x));
                self.elims(head, &es, d)
            }
            Term::Def(x, es) => {
                let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                // `(x, es) <- reifyPathPConstAsPath x es`.
                let (x, es) = self.path_p_const_as_path(x, es);
                self.reify_def(expand_anon_defs, x, &es, d)
            }
            Term::Con(c, ci, es) => {
                let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                self.reify_con(c, ci, &es, d)
            }
            Term::Lam(info, b) => {
                let info = self.arg_info(info);
                let free0 = crate::free::free_in(&mut self.tc.st.terms, 0, &b.body);
                let (x, e) =
                    self.reify_abs(b.name, b.kind, free0, |me| me.reify_term(true, b.body, d + 1))?;
                // #4160: with --show-implicit every lambda counts as
                // user-written, so AbstractToConcrete does not drop it.
                let mut info = info;
                if self.opts.show_implicit {
                    info.origin = Origin::UserWritten;
                }
                let binder = agda_syntax::common::unnamed_arg(info, a::mk_binder_(x));
                Ok(a::Expr::Lam(Box::new(expr::Lam {
                    info: expr_no_range(),
                    binding: a::mk_domain_free(binder),
                    body: e,
                })))
            }
            Term::Lit(l) => {
                let l = self.tc.st.terms.literal(l).into_owned();
                Ok(lit(l))
            }
            Term::Level(l) => self.reify_level(l, d + 1),
            Term::Pi(dom, b) => self.reify_pi(dom, b, d),
            Term::Sort(s) => self.reify_sort(s, d + 1),
            Term::MetaV(x, es) => {
                let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                self.reify_meta(x, &es, d)
            }
            Term::DontCare(u) => {
                if self.opts.show_irrelevant {
                    self.reify_term(expand_anon_defs, u, d + 1)
                } else {
                    Ok(underscore())
                }
            }
            Term::Dummy(kind, es) => {
                let es = self.tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
                match kind {
                    crate::syntax_internal::DummyKind::DummyNamed(s) => {
                        let h = lit(Literal::LitString(agda_utils::resolve(s).into()));
                        self.elims(h, &es, d)
                    }
                    crate::syntax_internal::DummyKind::DummyBrave(h) => {
                        let h = self.reify_term(true, h, d + 1)?;
                        self.elims(h, &es, d)
                    }
                }
            }
        }
    }

    /// `unSpine' prefixize`.
    fn un_spine(&mut self, v: TermId) -> TermId {
        let es: Vec<Elim> = self.tc.st.terms.spine(v).to_vec();
        if !es.iter().any(|e| matches!(e, Elim::Proj(..))) {
            return v;
        }
        let pfp = self.opts.postfix_projections;
        let prefixize = |me: &Self, o: ProjOrigin, f: QNameId| {
            (if pfp {
                o == ProjOrigin::ProjPrefix
            } else {
                o != ProjOrigin::ProjPostfix
            }) || me.tc.st.terms.qname(f).is_operator()
                // "postfix and system projections should still be turned
                // into head symbols *if* they have display forms attached"
                // (`hasDisplayForms`, InternalToAbstract.hs:499).
                || super::display_form::has_display_forms(me.tc, f)
        };
        if !es.iter().any(|e| matches!(e, Elim::Proj(o, f) if prefixize(self, *o, *f))) {
            return v;
        }
        #[derive(Clone, Copy)]
        enum Head {
            Var(u32),
            Def(QNameId),
            Meta(MetaId),
        }
        let head = match self.tc.st.terms.view(v) {
            Term::Var(i, _) => Head::Var(i),
            Term::Def(f, _) => Head::Def(f),
            Term::MetaV(m, _) => Head::Meta(m),
            _ => return v,
        };
        let build = |tc: &mut Tc<'_>, h: Head, es: &[Elim]| match h {
            Head::Var(i) => tc.st.terms.var(Tier::Scratch, i, es),
            Head::Def(f) => tc.st.terms.def(Tier::Scratch, f, es),
            Head::Meta(m) => tc.st.terms.meta_v(Tier::Scratch, m, es),
        };
        let info = self.tc.st.terms.intern_arg_info(default_arg_info());
        let mut h = head;
        let mut res: Vec<Elim> = Vec::new();
        for e in es {
            match e {
                Elim::Proj(o, f) if prefixize(self, o, f) => {
                    let inner = build(self.tc, h, &res);
                    h = Head::Def(f);
                    res = vec![Elim::Apply(info, inner)];
                }
                e => res.push(e),
            }
        }
        build(self.tc, h, &res)
    }

    /// The `I.Pi a b` arm of `reifyTerm`.
    fn reify_pi(&mut self, dom: DomId, b: Abs<Type>, d: u32) -> TCM<a::Expr> {
        let dm = self.tc.st.terms.dom(dom).clone();
        let info = self.arg_info(dm.info);
        if dm.is_finite && agda_syntax::common::is_irrelevant(&info) {
            return Err(ni("reifying a Partial type (mkPartial)"));
        }
        if dm.tactic.is_some() {
            return Err(ni("reifying a Pi with a tactic attribute"));
        }
        let dom_ty = match dm.sort {
            Some(s) => Type {
                sort: s,
                term: dm.value,
            },
            None => return Err(ni("reifying a Pi whose domain carries no sort")),
        };
        if b.kind == AbsKind::NoAbs && info.hiding == Hiding::NotHidden {
            // `uncurry (A.Fun noExprInfo) <$> reify (a, b')`.
            let a_e = self.reify_arg_type(&info, dom_ty, d)?;
            let b_e = self.reify_type(b.body, d + 1)?;
            return Ok(a::Expr::Fun(Box::new(expr::Fun {
                info: expr_no_range(),
                domain: a_e,
                codomain: b_e,
            })));
        }
        // `mkPi b =<< reify a` (the domain-free-Pi branch needs
        // `ePrintDomainFreePi`, which the goal display does not set).
        let free0 = b.kind == AbsKind::Abs
            && crate::free::free_in(&mut self.tc.st.terms, 0, &b.body);
        // `ifM (domainFree a (absBody b)) (pure $ Arg (domInfo a)
        // underscore) (reify a)`, `domainFree a b = df && freeIn 0 b &&
        // closed a`.
        let a_e = if self.domain_free_pi
            && free0
            && !crate::free::any_free_var(&mut self.tc.st.terms, |_| true, &dom_ty)
        {
            Arg::new(info.clone(), underscore())
        } else {
            self.reify_arg_type(&info, dom_ty, d)?
        };
        // `skipGeneralizedParameter`.
        let skip = !self.opts.show_generalized && info.origin == Origin::Generalization;
        let (x, body) =
            self.reify_abs(b.name, b.kind, free0, |me| me.reify_type(b.body, d + 1))?;
        if skip {
            return Ok(body);
        }
        let dom_name = self.dom_name(dm.name);
        let binder = Arg::new(
            a_e.info.clone(),
            agda_syntax::common::Named::new(dom_name, a::mk_binder_(x)),
        );
        let tb = a::TypedBinding::TBind(Box::new(a::binding::TBind {
            range: Range::None,
            info: a::TypedBindingInfo {
                tactic: Default::default(),
                finite: dm.is_finite,
            },
            names: List1::singleton(binder),
            ty: a_e.thing,
        }));
        Ok(a::Expr::Pi(Box::new(expr::Pi {
            info: expr_no_range(),
            telescope: List1::singleton(tb),
            body,
        })))
    }

    fn dom_name(
        &self,
        n: crate::syntax_internal::NamedNameId,
    ) -> Option<agda_syntax::common::NamedName> {
        self.tc.st.terms.named_name(n).cloned()
    }

    /// `instance Reify (Dom i)`: `Arg (d ^. dInfo) <$> reify (unDom d)`, for
    /// a *type* domain.  Note that this is `reify`, not `reifyWhen`: the
    /// domain of a `Pi` is always shown.
    fn reify_arg_type(&mut self, info: &ArgInfo, t: Type, d: u32) -> TCM<Arg<a::Expr>> {
        let e = self.reify_type(t, d + 1)?;
        Ok(Arg::new(info.clone(), e))
    }

    /// `instance Reify (Arg i)`: an argument the options say is not shown is
    /// reified as `_` (`reifyWhen False`).
    fn reify_arg(&mut self, info: &ArgInfo, v: TermId, d: u32) -> TCM<Arg<a::Expr>> {
        let shown = info.origin == Origin::ConversionFail
            || ((info.hiding != Hiding::Hidden || self.opts.show_implicit)
                && (!agda_syntax::common::is_irrelevant(info) || self.opts.show_irrelevant));
        let e = if shown {
            self.reify_term(true, v, d + 1)?
        } else {
            underscore()
        };
        Ok(Arg::new(info.clone(), e))
    }

    /// `elims e = nelims e . map (fmap unnamed)`.
    fn elims(&mut self, e: a::Expr, es: &[Elim], d: u32) -> TCM<a::Expr> {
        let named: Vec<NElim> = es.iter().map(|e| NElim { elim: *e, name: None }).collect();
        self.nelims(e, &named, d)
    }

    /// `nelims` (`InternalToAbstract.hs:109`): drops hidden arguments unless
    /// `--show-implicit`.
    fn nelims(&mut self, mut e: a::Expr, es: &[NElim], d: u32) -> TCM<a::Expr> {
        for ne in es {
            match ne.elim {
                Elim::IApply(_, _, r) => {
                    let r = self.reify_term(true, r, d + 1)?;
                    e = app(e, default_named(r));
                }
                Elim::Apply(info, v) => {
                    let info = self.arg_info(info);
                    let arg = self.reify_arg(&info, v, d)?;
                    let drop = if info.origin == Origin::ConversionFail {
                        false
                    } else {
                        info.hiding != Hiding::NotHidden && !self.opts.show_implicit
                    };
                    if !drop {
                        let arg = Arg::new(
                            arg.info,
                            agda_syntax::common::Named::new(ne.name.clone(), arg.thing),
                        );
                        e = a::Expr::App(Box::new(expr::App {
                            info: default_app_info_(),
                            fun: e,
                            arg,
                        }));
                    }
                }
                Elim::Proj(o, f) => {
                    self.check_display_failed(f)?;
                    let q = self.tc.st.terms.qname(f).clone();
                    self.check_display_origin(&q)?;
                    let p = a::Expr::Proj(Box::new(expr::Proj {
                        origin: ProjOrigin::ProjPrefix,
                        name: a::AmbiguousQName::unambiguous(q.clone()),
                    }));
                    if o == ProjOrigin::ProjPrefix {
                        // `nelimsProjPrefix`.
                        e = app(p, default_named(e));
                    } else if is_self(&e) {
                        e = p;
                    } else {
                        let p = a::Expr::Proj(Box::new(expr::Proj {
                            origin: o,
                            name: a::AmbiguousQName::unambiguous(q),
                        }));
                        e = app(e, default_named(p));
                    }
                }
            }
        }
        Ok(e)
    }

    /// `reify (x :: MetaId)` plus the `I.MetaV` arm of `reifyTerm`.
    fn reify_meta(&mut self, x: MetaId, es: &[Elim], d: u32) -> TCM<a::Expr> {
        if self.metas_bare {
            // `reifyTerm`'s `I.MetaV x _ | metasBare -> I.MetaV x []`, then
            // `reify x` with `b`: no number, no suggestion; an interaction
            // meta is `_`, any other becomes a new interaction point, which
            // `abstractToConcrete` prints as `?` (`preserveIIds` is off).
            let mv = self.tc.st.meta(x).clone();
            let mi = MetaInfo {
                range: self.tc.st.side.range(mv.info.range).clone(),
                scope: Default::default(),
                number: None,
                suggestion: None,
                kind: agda_syntax::info::MetaKind::UnificationMeta,
            };
            let _ = (es, d);
            return Ok(match self.interaction_of.get(&x) {
                Some(_) => a::Expr::Underscore(Box::new(mi)),
                // `Nothing | b -> do ii <- registerInteractionPoint False
                // noRange Nothing; connectInteractionPoint ii x; return $
                // A.QuestionMark mi' ii`: a second occurrence of the same
                // meta is then an interaction meta, and prints `_`.
                None if self.register_bare_metas => {
                    let ii = self.tc.st.push_interaction_point(crate::monad::base::RangeId::NONE);
                    self.tc.st.connect_interaction_point(ii, x);
                    let ii = agda_syntax::common::InteractionId(ii.0 as _);
                    self.interaction_of.insert(x, ii);
                    a::Expr::QuestionMark(Box::new(expr::QuestionMark { info: mi, id: ii }))
                }
                None => a::Expr::QuestionMark(Box::new(expr::QuestionMark {
                    info: mi,
                    id: agda_syntax::common::InteractionId(-1),
                })),
            });
        }
        let mv = self.tc.st.meta(x).clone();
        let suggestion = self.tc.st.meta_suggestion(x);
        let mi = MetaInfo {
            range: self.tc.st.side.range(mv.info.range).clone(),
            scope: Default::default(),
            number: Some(x),
            suggestion,
            kind: agda_syntax::info::MetaKind::UnificationMeta,
        };
        let head = match self.interaction_of.get(&x) {
            Some(ii) => a::Expr::QuestionMark(Box::new(expr::QuestionMark { info: mi, id: *ii })),
            // `_N`, under `goals::meta_number_printable`'s guards; see
            // `goals::render_goals`.
            None if super::goals::meta_number_printable(&self.tc.st, x) => {
                a::Expr::Underscore(Box::new(mi))
            }
            None => {
                return Err(ni(
                    "printing an unsolved non-interaction meta, whose number this port does not reproduce",
                ))
            }
        };
        // `dropIdentitySubs` (`InternalToAbstract.hs:676`): an argument that
        // is just the meta's own context variable, seen through the
        // checkpoint substitution between the meta's context and the one
        // being printed in, is not shown.
        //
        // Upstream's `local_chkpt` is the current checkpoint, which is the
        // printed goal's own ([`Reifier::base_checkpoint`]) extended by one
        // `raiseS 1` per binder this reifier went under (`addContext`).
        //
        // * `msub1`: the meta's checkpoint is an ancestor of the local one;
        //   compare `ρ(teleArgs meta_tel)` with the arguments.
        // * `msub2`: the local checkpoint is an ancestor of the meta's, which
        //   can only hold under no binder; compare `teleArgs meta_tel` with
        //   `ρ(es)`.
        // * neither: every argument is kept.
        let meta_ctx = self.tc.st.contexts.entries(mv.info.context).len();
        // `p = mvPermutation mv; applyPerm p vs = permute (takeP (size vs) p) vs`:
        // the meta's arguments are the context variables its permutation
        // keeps (positions left to right; those past the context are not
        // context arguments, `takeP`).
        let pos: Vec<usize> = match self.tc.st.meta_aux(mv.aux).and_then(|a| a.permutation.clone()) {
            Some(p) => p.iter().map(|&x| x as usize).filter(|&x| x < meta_ctx).collect(),
            None => (0..meta_ctx).collect(),
        };
        let under = (self.ctx.len().saturating_sub(self.base_ctx_len)) as u32;
        let mut drop = vec![false; es.len()];
        if !self.opts.show_identity_substitutions {
            let chk_x = mv.info.checkpoint;
            let chk_l = self.base_checkpoint;
            let terms = &mut self.tc.st.terms;
            let msub1 = self
                .tc
                .st
                .checkpoints
                .substitution_from(terms, Tier::Scratch, chk_x, chk_l);
            let view = |terms: &crate::syntax_internal::Terms, t: TermId| match terms.term(t) {
                Term::Var(j, sp) if sp.len == 0 => Some(j),
                _ => None,
            };
            if let Some(rho) = msub1 {
                for (i, e) in es.iter().take(pos.len()).enumerate() {
                    if let Elim::Apply(_, v) = e {
                        // `raiseS under ∘ ρ` applied to the variable.  A
                        // variable the checkpoint substitution strengthens
                        // away is upstream's lazy `__IMPOSSIBLE__`, which the
                        // comparison never forces when the argument is not a
                        // variable; it is not the argument either way.
                        let k = (meta_ctx - 1 - pos[i]) as u32;
                        let Some(x) = crate::substitute::try_lookup(&mut self.tc.st.terms, Tier::Scratch, rho, k) else {
                            continue;
                        };
                        let x = crate::substitute::raise(&mut self.tc.st.terms, Tier::Scratch, under, x);
                        let xv = view(&self.tc.st.terms, x);
                        drop[i] = xv.is_some() && xv == view(&self.tc.st.terms, *v);
                    }
                }
            } else if under == 0 {
                let msub2 = self.tc.st.checkpoints.substitution_from(
                    &mut self.tc.st.terms,
                    Tier::Scratch,
                    chk_l,
                    chk_x,
                );
                if let Some(rho) = msub2 {
                    for (i, e) in es.iter().take(pos.len()).enumerate() {
                        if let Elim::Apply(_, v) = e {
                            // A checkpoint substitution sends variables to
                            // variables, so `ρ v` is a bare variable exactly
                            // when `v` is: look that one up, rather than
                            // substitute into all of `v`, where a variable
                            // `ρ` strengthens away is upstream's lazy
                            // `__IMPOSSIBLE__` that the comparison never
                            // forces.
                            let Some(j) = view(&self.tc.st.terms, *v) else { continue };
                            let Some(y) = crate::substitute::try_lookup(&mut self.tc.st.terms, Tier::Scratch, rho, j) else {
                                continue;
                            };
                            let xv = Some((meta_ctx - 1 - pos[i]) as u32);
                            drop[i] = xv == view(&self.tc.st.terms, y);
                        }
                    }
                }
            }
        }
        // `addNames`: the kept arguments are named after the meta's
        // telescope, origin `Substitution`: `names = p `applyPerm`
        // teleNames meta_tel`, the context names the permutation keeps (the
        // same `pos` as above), so an argument past them (`_F v` for a
        // meta `_F : Set → Set` in a pruned context, `Fail/Issue2993`) is
        // unnamed.
        // `meta_tel` is `getContextTelescope` in the meta's closure.
        let names: Vec<agda_utils::Symbol> = {
            let mut cx = self.tc.st.contexts.entries(mv.info.context);
            cx.reverse();
            pos.iter().map(|&j| cx[j].name).collect()
        };
        let mut kept: Vec<NElim> = Vec::new();
        for (i, e) in es.iter().enumerate() {
            if drop[i] {
                continue;
            }
            let e = match *e {
                Elim::IApply(_, _, r) => {
                    let info = self.tc.st.terms.intern_arg_info(default_arg_info());
                    Elim::Apply(info, r)
                }
                Elim::Proj(..) => {
                    return Err(ni("reifying a meta applied to a projection (__IMPOSSIBLE__)"))
                }
                e => e,
            };
            let name = names.get(i).map(|s| {
                WithOrigin::new(
                    Origin::Inserted,
                    agda_syntax::common::unranged(arg_name_of(*s)),
                )
            });
            let e = match e {
                Elim::Apply(info, v) => {
                    let mut ai = self.arg_info(info);
                    if name.is_some() {
                        ai.origin = Origin::Substitution;
                    }
                    let info = self.tc.st.terms.intern_arg_info(ai);
                    Elim::Apply(info, v)
                }
                e => e,
            };
            kept.push(NElim { elim: e, name });
        }
        self.nelims(head, &kept, d)
    }

    /// The `I.Con c ci es` arm of `reifyTerm`.
    fn reify_con(
        &mut self,
        c: crate::syntax_internal::ConHeadId,
        ci: crate::syntax_internal::ConInfo,
        es: &[Elim],
        d: u32,
    ) -> TCM<a::Expr> {
        use agda_syntax::common::ConOrigin;
        let x = self.tc.st.terms.con_head(c).name;
        // `reifyDisplayForm x es $ …`.
        if let Some(e) = self.reify_display_form(x, es, d)? {
            return Ok(e);
        }
        let def = self.definition(x)?;
        if !def.display.is_empty() {
            return Err(ni("reifying a constructor with a display form"));
        }
        let (np, data) = match &def.the_def {
            Defn::Constructor(cd) => (cd.n_pars as usize, cd.data_name),
            _ => return Err(ni("reifying a constructor whose definition is not one")),
        };
        // `isRecordConstructor x`: a record whose constructor has no name of
        // its own prints as a record expression.
        let rec_unnamed = match self.definition(data)?.the_def {
            Defn::Record(ref r) => !r.named_con,
            _ => false,
        };
        if ci == ConOrigin::ConORec || rec_unnamed {
            // `recordExpression` (`InternalToAbstract.hs:541`): `A.Rec` of
            // the fields zipped with the arguments, keeping a field that is
            // visible (or an argument from a `ConversionFail`) unless
            // --show-implicit keeps them all.
            let fields: Vec<agda_syntax::common::Arg<QNameId>> = match self.definition(data)?.the_def {
                Defn::Record(ref r) => r.fields.to_vec(),
                _ => return Err(ni("reifying a record expression of a constructor that is not a record's")),
            };
            let mut args = Vec::with_capacity(es.len());
            for e in es {
                match e {
                    Elim::Apply(i, v) => args.push((*i, *v)),
                    _ => return Err(ni("reifying a record expression with a non-Apply elimination")),
                }
            }
            let mut assigns = Vec::new();
            for (f, (ai, v)) in fields.iter().zip(args) {
                let vi = self.tc.st.terms.arg_info(ai).clone();
                let keep = self.opts.show_implicit
                    || vi.origin == Origin::ConversionFail
                    || f.info.hiding == Hiding::NotHidden;
                if !keep {
                    continue;
                }
                let e = self.reify_term(true, v, d + 1)?;
                let name = self.tc.st.terms.qname(f.thing).name.concrete.clone();
                assigns.push(a::RecordAssign::Field(agda_syntax::concrete::FieldAssignment { name, expr: e }));
            }
            return Ok(a::Expr::Rec(Box::new(expr::Rec {
                kw: Default::default(),
                info: expr_no_range(),
                assigns: assigns.into_boxed_slice(),
            })));
        }
        if ci == ConOrigin::ConORecWhere {
            return Err(ni("reifying a record-where expression"));
        }
        let qx = self.tc.st.terms.qname(x).clone();
        self.check_display_origin(&qx)?;
        let h = a::Expr::Con(Box::new(a::AmbiguousQName::unambiguous(qx)));
        if es.is_empty() {
            return Ok(h);
        }
        if es.iter().any(|e| !matches!(e, Elim::Apply(..))) {
            return Err(ni("reifying a constructor with a non-Apply elimination"));
        }
        // `np == 0`, or the first regular argument is visible: `apps h es`.
        // Otherwise the parameters are kept as hidden `_`s, which `apps`
        // drops again unless --show-implicit — so with it off the two
        // branches print the same thing.
        if np != 0 && self.opts.show_implicit {
            return Err(ni("reifying a parameterised constructor under --show-implicit"));
        }
        self.elims(h, es, d)
    }

    /// `displayForm x es` with a with-function's `withDisplayForm`
    /// (`DisplayForm.hs`): the form's left-hand side is `arity` distinct
    /// variables, so it matches the first `arity` eliminations when they are
    /// all applications; kept only if `wellScoped`, every name of its
    /// right-hand side in scope.  Then `reify (DWithApp u us es0)`
    /// (`InternalToAbstract.hs:232`):
    ///
    /// ```haskell
    /// DWithApp u us es0 -> do
    ///   (e, es) <- reify (u, us)
    ///   elims (if null es then e else A.WithApp noExprInfo e es) =<< reify es0
    /// ```
    ///
    /// with `u = DDef f tqs` (`elims (A.Def f) =<< reify es`) and `us` the
    /// with-arguments, `DTerm`s (`reifyTerm False`).  `None`: the form is not
    /// used.
    fn reify_with_display(
        &mut self,
        wf: &super::display_form::WithDisplay,
        es: &[Elim],
        d: u32,
    ) -> TCM<Option<a::Expr>> {
        use super::display_form::DElim;
        let arity = wf.arity as usize;
        if es.len() < arity {
            return Ok(None);
        }
        let mut args: Vec<TermId> = Vec::with_capacity(arity);
        for e in &es[..arity] {
            match e {
                Elim::Apply(_, v) => args.push(*v),
                _ => return Ok(None),
            }
        }
        // `wellScoped`.
        let mut names: Vec<QNameId> = vec![wf.parent];
        for e in &wf.tqs {
            match e {
                DElim::Apply(_, t) => self.dterm_names(t, &mut names, 0)?,
                DElim::Proj(..) => return Err(ni("reifying a with-function whose parent has a copattern")),
            }
        }
        let scoped = names.iter().all(|q| {
            let qn = self.tc.st.terms.qname(*q).clone();
            !self
                .scope
                .inverse_scope_lookup_name_(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &qn)
                .is_empty()
        });
        if !scoped {
            return Ok(None);
        }
        let pq = self.tc.st.terms.qname(wf.parent).clone();
        let mut e = a::Expr::def(pq);
        let mut pargs: Vec<(ArgInfo, a::Expr)> = Vec::with_capacity(wf.tqs.len());
        for el in &wf.tqs {
            if let DElim::Apply(info, t) = el {
                let x = self.reify_dterm_arg(wf, &args, info, t, d)?;
                pargs.push((info.clone(), x));
            }
        }
        e = self.apps_reified(e, pargs);
        let mut ws: Vec<a::Expr> = Vec::with_capacity(wf.with_args.len());
        for &k in &wf.with_args {
            let v = args[arity - 1 - k as usize];
            ws.push(self.reify_term(false, v, d + 1)?);
        }
        let e = match List1::from_vec(ws) {
            Some(args) => a::Expr::WithApp(Box::new(expr::WithApp { info: expr_no_range(), fun: e, args })),
            None => e,
        };
        Ok(Some(self.elims(e, &es[arity..], d)?))
    }

    /// The names a `DisplayTerm` mentions (`namesIn`), for `wellScoped`.
    fn dterm_names(&mut self, t: &super::display_form::DTerm, out: &mut Vec<QNameId>, k: u32) -> TCM<()> {
        use super::display_form::DTerm;
        if k > MAX_DEPTH {
            return Err(ni("a with display form nested deeper than the printer's bound"));
        }
        match t {
            DTerm::Var(_) | DTerm::Wild | DTerm::Lit(_) => {}
            DTerm::Con(c, _, xs) => {
                out.push(self.tc.st.terms.con_head(*c).name);
                for (_, x) in xs {
                    self.dterm_names(x, out, k + 1)?;
                }
            }
            DTerm::Def(q, xs) => {
                out.push(*q);
                for (_, x) in xs {
                    self.dterm_names(x, out, k + 1)?;
                }
            }
            DTerm::Dot(v) => {
                let mut work = vec![(*v, 0u32)];
                while let Some((u, j)) = work.pop() {
                    if j > MAX_DEPTH {
                        return Err(ni("a with display form nested deeper than the printer's bound"));
                    }
                    match self.tc.st.terms.view(u) {
                        Term::Def(q, _) => out.push(q),
                        Term::Con(c, _, _) => out.push(self.tc.st.terms.con_head(c).name),
                        Term::Var(..) | Term::Lit(_) => {}
                        _ => return Err(ni("a with display form with a dot term this printer does not search")),
                    }
                    for e in self.tc.st.terms.spine(u).to_vec() {
                        match e {
                            Elim::Apply(_, w) => work.push((w, j + 1)),
                            _ => return Err(ni("a with display form with a dot term this printer does not search")),
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `reify (Arg info t)` for a `DisplayTerm` argument: `reifyWhen` its
    /// visibility, as [`Self::reify_arg`].
    fn reify_dterm_arg(
        &mut self,
        wf: &super::display_form::WithDisplay,
        args: &[TermId],
        info: &ArgInfo,
        t: &super::display_form::DTerm,
        d: u32,
    ) -> TCM<a::Expr> {
        let shown = info.origin == Origin::ConversionFail
            || ((info.hiding != Hiding::Hidden || self.opts.show_implicit)
                && (!agda_syntax::common::is_irrelevant(info) || self.opts.show_irrelevant));
        if shown {
            self.reify_dterm(wf, args, t, d + 1)
        } else {
            Ok(underscore())
        }
    }

    /// `instance Reify DisplayTerm`, with the form's variables instantiated
    /// by `args`:
    ///
    /// ```haskell
    /// DTerm' v es  -> elims ==<< (reifyTerm False v, reify es)
    /// DDot'  v es  -> elims ==<< (reify v, reify es)
    /// DCon c ci vs -> recOrCon (conName c) ci =<< reify vs
    /// DDef f es    -> elims (A.Def f) =<< reify es
    /// ```
    ///
    /// The `wild` of a parent variable the with-function drops is a `Def`
    /// of a fresh `NoName`, printed `_`.
    fn reify_dterm(
        &mut self,
        wf: &super::display_form::WithDisplay,
        args: &[TermId],
        t: &super::display_form::DTerm,
        d: u32,
    ) -> TCM<a::Expr> {
        use super::display_form::DTerm;
        self.depth(d)?;
        let arity = wf.arity as usize;
        match t {
            DTerm::Var(j) => {
                let v = *args
                    .get(arity.wrapping_sub(1).wrapping_sub(*j as usize))
                    .ok_or_else(|| ni("a with display form variable out of range"))?;
                self.reify_term(false, v, d + 1)
            }
            DTerm::Wild => Ok(underscore()),
            DTerm::Lit(l) => {
                let l = self.tc.st.terms.literal(*l).into_owned();
                Ok(lit(l))
            }
            DTerm::Con(c, ci, xs) => {
                // `recOrCon`: a record constructor prints as a record
                // expression when it has no name of its own or the user
                // wrote one.
                let x = self.tc.st.terms.con_head(*c).name;
                let def = self.definition(x)?;
                let data = match &def.the_def {
                    Defn::Constructor(cd) => cd.data_name,
                    _ => return Err(ni("reifying a constructor whose definition is not one")),
                };
                if let Defn::Record(ref r) = self.definition(data)?.the_def {
                    if !r.named_con || *ci == agda_syntax::common::ConOrigin::ConORec {
                        return Err(ni("reifying a record expression in a with display form"));
                    }
                }
                let qx = self.tc.st.terms.qname(x).clone();
                let h = a::Expr::Con(Box::new(a::AmbiguousQName::unambiguous(qx)));
                let mut ys = Vec::with_capacity(xs.len());
                for (i, x) in xs {
                    ys.push((i.clone(), self.reify_dterm_arg(wf, args, i, x, d)?));
                }
                Ok(self.apps_reified(h, ys))
            }
            DTerm::Def(q, xs) => {
                let h = a::Expr::def(self.tc.st.terms.qname(*q).clone());
                let mut ys = Vec::with_capacity(xs.len());
                for (i, x) in xs {
                    ys.push((i.clone(), self.reify_dterm_arg(wf, args, i, x, d)?));
                }
                Ok(self.apps_reified(h, ys))
            }
            DTerm::Dot(v) => {
                // `v` is in the parent's context: its variables are the
                // form's under `ren`, then the matched arguments.
                let mut us: Vec<TermId> = Vec::with_capacity(wf.ren.len());
                for r in &wf.ren {
                    us.push(match r {
                        Some(j) => *args
                            .get(arity.wrapping_sub(1).wrapping_sub(*j as usize))
                            .ok_or_else(|| ni("a with display form variable out of range"))?,
                        // Not free in `v` (`dot_d`); any term will do.
                        None => self.tc.st.terms.dummy(Tier::Scratch, agda_utils::Symbol::from("with-display"), &[]),
                    });
                }
                let rho = crate::substitute::parallel_s(&mut self.tc.st.terms, &us);
                let v2 = crate::substitute::apply_subst_term(&mut self.tc.st.terms, Tier::Scratch, rho, *v);
                self.reify_term(true, v2, d + 1)
            }
        }
    }

    /// `apps e args` on arguments already reified: `nelims`'s rule, a
    /// hidden argument is dropped unless --show-implicit (or it is a
    /// `ConversionFail`'s).
    fn apps_reified(&self, mut e: a::Expr, args: Vec<(ArgInfo, a::Expr)>) -> a::Expr {
        for (info, x) in args {
            let drop = info.origin != Origin::ConversionFail
                && info.hiding != Hiding::NotHidden
                && !self.opts.show_implicit;
            if !drop {
                e = a::Expr::App(Box::new(expr::App {
                    info: default_app_info_(),
                    fun: e,
                    arg: Arg::new(info, agda_syntax::common::Named::new(None, x)),
                }));
            }
        }
        e
    }

    fn definition(&self, x: QNameId) -> TCM<crate::monad::state::Definition> {
        let id = self
            .tc
            .st
            .def_id(x)
            .ok_or_else(|| ni("reifying a name with no definition"))?;
        self.tc
            .st
            .definition(id)
            .cloned()
            .ok_or_else(|| ni("reifying a name whose definition is not decoded"))
    }


    /// `reifyExtLam x ai npars msys cls es` (`InternalToAbstract.hs:957-990`):
    /// an extended lambda prints as its clauses, each applied to the
    /// lambda-lifted context arguments (`apply pars`) and reified as a
    /// `NamedClause x False`.  `es` past the `npars` parameters are applied
    /// to the lambda.  The clauses the cubical coverage checker generated
    /// (`hasDefP`) are not printed (`insClause`).
    ///
    /// Refused: a lambda with a system (`extLamSys`), and a clause whose
    /// function has display forms (`reifyDisplayFormP`).
    #[allow(clippy::too_many_arguments)]
    fn reify_ext_lam(
        &mut self,
        x: QNameId,
        qx: &a::QName,
        def: &crate::monad::state::Definition,
        npars: usize,
        clauses: &[crate::syntax_internal::Clause],
        es: &[Elim],
        d: u32,
    ) -> TCM<a::Expr> {
        if !def.display.is_empty() {
            return Err(ni("reifying an extended lambda with a display form"));
        }
        // `(pares, rest) = splitAt npars es; pars = fromMaybe __IMPOSSIBLE__ $
        // allApplyElims pares`.
        let k = npars.min(es.len());
        let (pares, rest) = es.split_at(k);
        let mut pars = Vec::with_capacity(k);
        for e in pares {
            match e {
                Elim::Apply(_, v) => pars.push(*v),
                _ => return Err(ni("an extended lambda's parameter that is not an application (__IMPOSSIBLE__)")),
            }
        }
        // `locallyTC ePrintingPatternLambdas (x :)`.
        self.printing_pattern_lambdas.push(x);
        let r = (|| -> TCM<Vec<a::Clause>> {
            let mut out = Vec::with_capacity(clauses.len());
            for cl in clauses {
                if crate::iapply_confluence::has_def_p(&cl.named_pats) {
                    continue;
                }
                let cl = crate::reflection::quote::apply_clause(self.tc, cl.clone(), &pars)?;
                out.push(self.reify_named_clause(qx, &cl, d + 1)?);
            }
            Ok(out)
        })();
        self.printing_pattern_lambdas.pop();
        let cls = r?;
        // `erased = case getQuantity ai of Quantity0 o -> Erased o;
        // Quantityω o -> NotErased o; Quantity1 o -> __IMPOSSIBLE__`.
        let Some(erased) = agda_syntax::common::erased_from_quantity(&def.modality.quantity) else {
            return Err(ni("an extended lambda of quantity 1 (__IMPOSSIBLE__)"));
        };
        let lam = match List1::from_vec(cls) {
            None => a::Expr::AbsurdLam(Box::new(expr::AbsurdLam {
                info: expr_no_range(),
                hiding: Hiding::NotHidden,
            })),
            Some(cls) => {
                // `mkDefInfo cx noFixity' PublicAccess ConcreteDef (getRange x)`.
                let def_info = agda_syntax::info::DefInfo::new(
                    qx.name.clone(),
                    Default::default(),
                    agda_syntax::common::Access::PublicAccess,
                    agda_syntax::common::IsAbstract::ConcreteDef,
                    agda_syntax::position::Range::None,
                );
                a::Expr::ExtendedLam(Box::new(expr::ExtendedLam {
                    info: expr_no_range(),
                    def_info,
                    erased,
                    name: qx.clone(),
                    clauses: cls,
                }))
            }
        };
        let rest = rest.to_vec();
        self.elims(lam, &rest, d)
    }

    /// `reify (NamedClause f False cl)` (`InternalToAbstract.hs:1465-1505`):
    /// in the context extended by the clause telescope, the body and the
    /// patterns, the left-hand side's implicit patterns stripped except those
    /// binding a name the body uses (`stripImps rhsUsedNames`).  No module
    /// parameters are dropped (`toDrop = False`).
    fn reify_named_clause(
        &mut self,
        qx: &a::QName,
        cl: &crate::syntax_internal::Clause,
        d: u32,
    ) -> TCM<a::Clause> {
        self.depth(d)?;
        // `addContext (clauseTel cl)`: fresh, not-in-scope names.
        let n0 = self.ctx.len();
        for e in cl.tel.entries.iter() {
            let s = agda_utils::resolve(e.name);
            let s = if s.is_empty() || s == "_" { "x".to_owned() } else { s.to_string() };
            let mut x = self.fresh_name(&s);
            x.map_concrete(agda_syntax::concrete::name::LensInScope::set_not_in_scope);
            self.ctx.push(x);
        }
        let r = (|| -> TCM<(Option<a::Expr>, Vec<NamedArg<a::Pattern>>)> {
            let body = match cl.body {
                Some(b) => Some(self.reify_term(true, b, d + 1)?),
                None => None,
            };
            let ps = self.reify_patterns(&cl.named_pats, d + 1)?;
            Ok((body, ps))
        })();
        self.ctx.truncate(n0);
        let (body, ps) = r?;
        // `stripImps rhsUsedNames params lhs` with `params = []`.
        let ps = if self.opts.show_implicit {
            ps.into_iter().map(super::make_case::remove_name_unless_user_written).collect()
        } else {
            let keep: rustc_hash::FxHashSet<agda_syntax::common::NameId> = match &body {
                Some(e) => agda_syntax::abstract_syntax::used_names::all_used_names(e)
                    .into_iter()
                    .map(|n| n.id)
                    .collect(),
                None => Default::default(),
            };
            super::make_case::strip_implicits(&keep, &[], &ps)?
        };
        let lhs = agda_syntax::abstract_syntax::pattern::spine_to_lhs(a::SpineLHS {
            info: agda_syntax::info::LHSInfo {
                range: agda_syntax::position::Range::None,
                ellipsis: cl.ellipsis.clone(),
            },
            def_name: qx.clone(),
            pats: ps.into_boxed_slice(),
        });
        let rhs = match body {
            Some(e) => a::RHS::RHS(Box::new(a::rhs::Rhs { expr: e, concrete: None })),
            None => a::RHS::AbsurdRHS,
        };
        Ok(a::Clause {
            lhs,
            stripped_pats: Box::new([]),
            rhs,
            where_decls: a::no_where_decls(),
            catchall: cl.catchall.clone(),
        })
    }
    /// `reifyDef expandAnonDefs x es` and `reifyDef'`.
    /// `reifyPathPConstAsPath` (`InternalToAbstract.hs:442`): `PathP l t lhs
    /// rhs` whose line `t` is constant prints as `Path` (the `BUILTIN PATH`,
    /// `_≡_`) with the line's body as its hidden type argument.
    ///
    /// ```haskell
    /// reifyPathPConstAsPath x es@[I.Apply l, I.Apply t, I.Apply lhs, I.Apply rhs] = do
    ///    mpath  <- getBuiltinName' builtinPath
    ///    mpathp <- getBuiltinName' builtinPathP
    ///    let fallback = return (x,es)
    ///    case (,) <$> mpath <*> mpathp of
    ///      Just (path,pathp) | x == pathp -> do
    ///        let a = case unArg t of
    ///                 I.Lam _ (NoAbs _ b)    -> Just b
    ///                 I.Lam _ (Abs   _ b)
    ///                   | not $ 0 `freeIn` b -> Just (strengthen impossible b)
    ///                 _                      -> Nothing
    ///        case a of
    ///          Just a -> return (path, [I.Apply l, I.Apply (setHiding Hidden $ defaultArg a), I.Apply lhs, I.Apply rhs])
    ///          Nothing -> fallback
    ///      _ -> fallback
    /// reifyPathPConstAsPath x es = return (x,es)
    /// ```
    fn path_p_const_as_path(&mut self, x: QNameId, es: Vec<Elim>) -> (QNameId, Vec<Elim>) {
        let [l @ Elim::Apply(..), Elim::Apply(_, t), lhs @ Elim::Apply(..), rhs @ Elim::Apply(..)] = es[..] else {
            return (x, es);
        };
        let (Some(path), Some(pathp)) = (
            get_builtin_name(self.tc.st, BuiltinId::BuiltinPath),
            get_builtin_name(self.tc.st, BuiltinId::BuiltinPathP),
        ) else {
            return (x, es);
        };
        if x != pathp {
            return (x, es);
        }
        let Term::Lam(_, b) = self.tc.st.terms.view(t) else {
            return (x, es);
        };
        let a = match b.kind {
            AbsKind::NoAbs => b.body,
            AbsKind::Abs => {
                if crate::free::free_in(&mut self.tc.st.terms, 0, &b.body) {
                    return (x, es);
                }
                let terms = &mut self.tc.st.terms;
                let rho = crate::substitute::id_s();
                let rho = crate::substitute::strengthen_s(terms, 1, rho);
                crate::substitute::apply_subst_term(terms, Tier::Scratch, rho, b.body)
            }
        };
        let mut ai = default_arg_info();
        ai.hiding = Hiding::Hidden;
        let ai = self.tc.st.terms.intern_arg_info(ai);
        (path, vec![l, Elim::Apply(ai, a), lhs, rhs])
    }

    fn reify_def(&mut self, _expand_anon_defs: bool, x: QNameId, es: &[Elim], d: u32) -> TCM<a::Expr> {
        // `I.Def x es -> reifyDisplayForm x es $ reifyDef expandAnonDefs x es`.
        if let Some(e) = self.reify_display_form(x, es, d)? {
            return Ok(e);
        }
        let qx = self.tc.st.terms.qname(x).clone();
        self.check_display_origin(&qx)?;
        // A with-function (`funWith`, which this port does not record; the
        // scope checker names them `with-N`) displays through its
        // `withDisplayForm` (`TypeChecking/With.hs`), where one was made
        // (`interaction::display_form::with_display_form`).  A form that
        // does not match or is not `wellScoped` is not used, and the name
        // prints as itself (`reifyDef`).
        if qx.name.concrete.to_string().starts_with("with-") {
            let wf = self.tc.st.display.as_deref().and_then(|ds| ds.with_forms.get(&x).cloned());
            let Some(wf) = wf else {
                return Err(ni("reifying a with-function (its display form is not ported)"));
            };
            if let Some(e) = self.reify_with_display(&wf, es, d)? {
                return Ok(e);
            }
        }
        // `reifyDef True x es` reduces a copy that is not in scope
        // (`reduceDefCopy`); copies refuse below, so the only remaining case
        // is a name that is in scope, where upstream goes straight on.
        let n = (self.module_free_vars)(self.tc, x);
        let Some(id) = self.tc.st.def_id(x) else {
            // "If the definition is not (yet) in the signature, we just do
            // the obvious."
            let rest = es.get(n.min(es.len())..).unwrap_or(&[]).to_vec();
            return self.elims(a::Expr::def(qx), &rest, d);
        };
        let Some(def) = self.tc.st.definition(id).cloned() else {
            return Err(ni("reifying a name whose definition is not decoded"));
        };
        if def.copy && _expand_anon_defs {
            // `reifyDef True x es = ifM (not . null . inverseScopeLookupName x
            // <$> getScope) (reifyDef' x es) $ … reduceDefCopy x es`: a copy
            // that is in scope prints as itself; one that is not is unfolded
            // (its one clause, `x = y ts`) and printed with `reifyTerm False`.
            let in_scope = !self
                .scope
                .inverse_scope_lookup_name_(agda_syntax::scope::base::AllowAmbiguousNames::AmbiguousConProjs, &qx)
                .is_empty();
            if !in_scope {
                let cl = match &def.the_def {
                    Defn::Function(f) => match &f.clauses[..] {
                        [cl] => Some(cl.clone()),
                        _ => None,
                    },
                    Defn::Datatype(dd) => dd.clause.clone(),
                    Defn::Record(r) => r.clause.clone(),
                    _ => None,
                };
                let Some(cl) = cl else {
                    return Err(ni("reifying an out-of-scope module-application copy with no single clause"));
                };
                let Some(body) = cl.body else {
                    return Err(ni("reifying an out-of-scope module-application copy with no body"));
                };
                // `reduceDef_`: `appDefE_` on the one clause.  A copy made
                // under module parameters (`module _ (C : …) where module
                // C = M C`) is abstracted over them: its patterns are
                // variables, one per entry of its telescope
                // (`copyDef`'s `abstract`).
                let m = cl.named_pats.len();
                if let Defn::Function(f) = &def.the_def {
                    if f.terminates == Some(false) {
                        return Err(ni("reifying an out-of-scope copy that does not terminate"));
                    }
                }
                if m > es.len() {
                    // `etaArgs`: the `unlamView` of an underapplied copy.
                    return Err(ni("reifying an out-of-scope module-application copy applied to too few arguments"));
                }
                let v = if m == 0 {
                    crate::substitute::apply_elims(&mut self.tc.st.terms, Tier::Scratch, body, es)
                } else {
                    if cl.tel.len() != m {
                        return Err(ni("reifying an out-of-scope module-application copy with an odd clause"));
                    }
                    let mut us: Vec<Option<TermId>> = vec![None; m];
                    for (p, e) in cl.named_pats.iter().zip(es.iter()) {
                        let (crate::syntax_internal::Pattern::VarP(_, x), Elim::Apply(_, u)) = (&p.thing.thing, e) else {
                            return Err(ni("reifying an out-of-scope module-application copy with a non-variable pattern"));
                        };
                        match us.get_mut(x.index as usize) {
                            Some(slot @ None) => *slot = Some(*u),
                            _ => return Err(ni("reifying an out-of-scope module-application copy with an odd clause")),
                        }
                    }
                    let Some(us) = us.into_iter().collect::<Option<Vec<TermId>>>() else {
                        return Err(ni("reifying an out-of-scope module-application copy with an odd clause"));
                    };
                    let rho = crate::substitute::parallel_s(&mut self.tc.st.terms, &us);
                    let t = crate::substitute::apply_subst_term(&mut self.tc.st.terms, Tier::Scratch, rho, body);
                    crate::substitute::apply_elims(&mut self.tc.st.terms, Tier::Scratch, t, &es[m..])
                };
                // `reify v`, i.e. `reifyTerm True v`.
                return self.reify_term(true, v, d + 1);
            }
        }
        if !def.display.is_empty() {
            return Err(ni("reifying a name with a display form"));
        }
        let mut proper_projection = false;
        let mut pad: Vec<ArgInfo> = Vec::new();
        let mut rest_from = n.min(es.len());
        if let Defn::Function(f) = &def.the_def {
            // `Function{ funCompiled = Just Fail{}, funClauses = [cl] } |
            // isAbsurdLambdaName x` (`InternalToAbstract.hs:785`): the
            // arguments before the absurd pattern are dropped, and the rest
            // applied to `λ ()` at the pattern's hiding.
            let absurd_name = self.tc.st.terms.qname(x).name.concrete.to_string().starts_with(".absurdlambda");
            if absurd_name {
                let [cl] = &f.clauses[..] else {
                    return Err(ni("reifying an absurd lambda with other than one clause"));
                };
                if cl.body.is_some() {
                    return Err(ni("reifying an absurd lambda whose clause has a body"));
                }
                let Some((p, ps)) = cl.named_pats.split_last() else {
                    return Err(ni("reifying an absurd lambda with no pattern"));
                };
                let h = p.info.hiding;
                let n = ps.len();
                let al = a::Expr::AbsurdLam(Box::new(expr::AbsurdLam { info: expr_no_range(), hiding: h }));
                if n > es.len() {
                    // "We don't have all arguments before the absurd one!"
                    // (`InternalToAbstract.hs:792-799`): a `λ x →` per
                    // missing argument, named after the pattern variable.
                    // (An eta-contracted clause body, `Rules/Def.hs:355`.)
                    let mut vars: Vec<(ArgInfo, String)> = Vec::with_capacity(n - es.len());
                    for p in &ps[es.len()..] {
                        let crate::syntax_internal::Pattern::VarP(_, x) = &p.thing.thing else {
                            // `name _ = __IMPOSSIBLE__`: only variables come
                            // before the absurd pattern.
                            return Err(ni("reifying an absurd lambda with a non-variable pattern before the absurd one"));
                        };
                        vars.push((p.info.clone(), agda_utils::resolve(x.name).to_string()));
                    }
                    // `foldr ($) absLam <$> mapM lam vars`: names are made
                    // left to right, the lambdas nest right to left.
                    let names: Vec<a::Name> = vars.iter().map(|(_, s)| self.fresh_name(s)).collect();
                    let mut e = al;
                    for ((info, _), x) in vars.into_iter().zip(names).rev() {
                        let binder = agda_syntax::common::unnamed_arg(info, a::mk_binder_(x));
                        e = a::Expr::Lam(Box::new(expr::Lam {
                            info: expr_no_range(),
                            binding: a::mk_domain_free(binder),
                            body: e,
                        }));
                    }
                    return Ok(e);
                }
                let rest = es[n..].to_vec();
                return self.elims(al, &rest, d);
            }
            // `Function{ funExtLam = Just (ExtLamInfo m b sys) }`, display
            // forms on and `x` not already being printed (#3004): its
            // clauses.  Inside its own body it prints as its name, which the
            // printer refuses (a generated name).
            if let Some((npars, kind)) = f.ext_lam {
                if kind == crate::monad::state::EXT_LAM_SYSTEM {
                    return Err(ni("reifying an extended lambda with a system (extLamSys)"));
                }
                if !self.printing_pattern_lambdas.contains(&x) {
                    let cls = f.clauses.clone();
                    return self.reify_ext_lam(x, &qx, &def, npars as usize, &cls, es, d);
                }
            }
            if f.with.is_some() {
                return Err(ni("reifying a with-function (its display form is not ported)"));
            }
            if let Some(p) = &f.projection {
                proper_projection = p.orig.is_some();
                let np = p.index as usize;
                if np > 0 {
                    // The padding of `reifyDef'`'s projection-like branch:
                    // the `np - 1` dropped arguments come back as named
                    // underscores, of which only the visible ones survive
                    // without --show-implicit.
                    let doms = self.pi_doms(def.ty.get(), np.saturating_sub(1))?;
                    let pad_all: Vec<ArgInfo> = doms;
                    let pad_drop: Vec<ArgInfo> = pad_all.into_iter().skip(n).collect();
                    let pad_len = np.saturating_sub(1);
                    rest_from = n.saturating_sub(pad_len).min(es.len());
                    if self.opts.show_implicit {
                        return Err(ni("reifying a projection-like call under --show-implicit"));
                    }
                    pad.extend(pad_drop.into_iter().filter(|ai| ai.hiding == Hiding::NotHidden));
                }
            }
        }
        if !self.opts.show_implicit && discontiguous(&self.tc.st.terms, es) {
            return Err(ni("reifying a call with a forced implicit argument (nameElims)"));
        }
        let hd0 = if proper_projection {
            a::Expr::Proj(Box::new(expr::Proj {
                origin: ProjOrigin::ProjPrefix,
                name: a::AmbiguousQName::unambiguous(qx),
            }))
        } else {
            a::Expr::def(qx)
        };
        let mut hd = hd0;
        for info in pad {
            hd = a::Expr::App(Box::new(expr::App {
                info: default_app_info_(),
                fun: hd,
                arg: Arg::new(info, unnamed(underscore())),
            }));
        }
        let rest = es[rest_from..].to_vec();
        self.elims(hd, &rest, d)
    }

    /// The `ArgInfo`s of the first `k` domains of a type, by a syntactic
    /// `Pi` view (`telViewUpTo`); refuses if the type is not that many `Pi`s.
    fn pi_doms(&mut self, t: Type, k: usize) -> TCM<Vec<ArgInfo>> {
        let mut out = Vec::with_capacity(k);
        let mut cur = t.term;
        while out.len() < k {
            let cur_i = crate::reduce::instantiate(self.tc, cur)?;
            match self.tc.st.terms.view(cur_i) {
                Term::Pi(dom, b) => {
                    let info = self.tc.st.terms.dom(dom).info;
                    out.push(self.arg_info(info));
                    cur = b.body.term;
                }
                _ => return Err(ni("telViewUpTo on a type that is not a Pi")),
            }
        }
        Ok(out)
    }

    /* ------------------------------------------------------------------ */
    /* Patterns                                                            */
    /* ------------------------------------------------------------------ */

    /// `reifyPatterns` (`InternalToAbstract.hs:1323`), in the context of the
    /// clause telescope (`self.ctx`).
    pub fn reify_patterns(
        &mut self,
        ps: &[NamedArg<crate::syntax_internal::DeBruijnPattern>],
        d: u32,
    ) -> TCM<Vec<NamedArg<a::Pattern>>> {
        self.depth(d)?;
        let mut out = Vec::with_capacity(ps.len());
        for p in ps {
            let q = self.reify_pat(&p.thing.thing, d + 1)?;
            let mut np = Arg::new(
                p.info.clone(),
                agda_syntax::common::Named {
                    name: p.thing.name.clone(),
                    thing: q,
                },
            );
            // `stripHidingFromPostfixProj`.
            if let a::Pattern::ProjP(pp) = &np.thing.thing {
                if pp.origin != ProjOrigin::ProjPrefix {
                    np.info.hiding = Hiding::NotHidden;
                }
            }
            // `stripNameFromExplicit` (#4399 strips empty names too).
            let strip = agda_syntax::common::visible(&np.info.hiding)
                || match &np.thing.name {
                    None => true,
                    Some(n) => {
                        let s = agda_utils::resolve(n.thing.thing);
                        s.is_empty() || s == "_"
                    }
                };
            if strip {
                np.thing.name = None;
            }
            out.push(np);
        }
        Ok(out)
    }

    fn reify_pat(
        &mut self,
        p: &crate::syntax_internal::DeBruijnPattern,
        d: u32,
    ) -> TCM<a::Pattern> {
        use crate::syntax_internal::{PatOrigin, Pattern as IP};
        use agda_syntax::info::pat_no_range;
        self.depth(d)?;
        let keep_vars = self.opts.keep_pattern_variables;
        let info_of = |me: &Self, i: crate::syntax_internal::PatternInfoId| {
            me.tc.st.terms.pattern_info(i).clone()
        };
        // `Just (PatternInfo PatOLit asB) <- patternInfo p`: an expanded
        // literal pattern.
        let pinfo = match p {
            IP::VarP(i, _) | IP::DotP(i, _) | IP::LitP(i, _) | IP::IApplyP(i, ..) | IP::DefP(i, ..) => {
                Some(info_of(self, *i))
            }
            IP::ConP(_, cpi, _) => Some(info_of(self, cpi.info)),
            IP::ProjP(..) => None,
        };
        if let Some(pi) = &pinfo {
            if pi.origin == PatOrigin::PatOLit {
                let v = crate::rules::lhs::unify::pattern_to_term(self.tc, p)?;
                let v = crate::reduce::reduce(self.tc, v)?;
                return match self.tc.st.terms.view(v) {
                    Term::Lit(l) => {
                        let l = self.tc.st.terms.literal(l).into_owned();
                        self.add_as_bindings(&pi.as_names, lit_p(l))
                    }
                    _ => Err(ni("an expanded literal pattern that is not a literal (__IMPOSSIBLE__)")),
                };
            }
        }
        match p {
            IP::VarP(i, x) => {
                let pi = info_of(self, *i);
                let q = match &pi.origin {
                    PatOrigin::PatODot => {
                        let v = self.tc.st.terms.var(Tier::Scratch, x.index, &[]);
                        self.reify_dot_p(keep_vars, &pi.origin, v, d)?
                    }
                    PatOrigin::PatOWild => a::Pattern::WildP(Box::new(pat_no_range())),
                    PatOrigin::PatOAbsurd => a::Pattern::AbsurdP(Box::new(pat_no_range())),
                    _ => self.reify_var_p(x)?,
                };
                self.add_as_bindings(&pi.as_names, q)
            }
            IP::DotP(i, v) => {
                let pi = info_of(self, *i);
                let q = match &pi.origin {
                    PatOrigin::PatOWild => a::Pattern::WildP(Box::new(pat_no_range())),
                    PatOrigin::PatOAbsurd => a::Pattern::AbsurdP(Box::new(pat_no_range())),
                    // "If Agda turned a user variable @x@ into @.x@, print it
                    // back as @x@."
                    PatOrigin::PatOVar(x) => match self.tc.st.terms.view(*v) {
                        Term::Var(j, es) if es.len == 0 => {
                            let x2 = self
                                .name_of_bv(j)
                                .ok_or_else(|| ni("a dot pattern variable outside the clause context"))?;
                            if agda_utils::resolve(*x) == x2.concrete.to_string() {
                                a::Pattern::VarP(Box::new(a::mk_bind_name(x2)))
                            } else {
                                self.reify_dot_p(keep_vars, &pi.origin, *v, d)?
                            }
                        }
                        _ => self.reify_dot_p(keep_vars, &pi.origin, *v, d)?,
                    },
                    o => self.reify_dot_p(keep_vars, o, *v, d)?,
                };
                self.add_as_bindings(&pi.as_names, q)
            }
            IP::LitP(i, l) => {
                let pi = info_of(self, *i);
                let l = self.tc.st.terms.literal(*l).into_owned();
                self.add_as_bindings(&pi.as_names, lit_p(l))
            }
            IP::ProjP(o, q) => {
                let qn = self.tc.st.terms.qname(*q).clone();
                Ok(a::Pattern::ProjP(Box::new(a::pat::ProjP {
                    info: pat_no_range(),
                    origin: *o,
                    name: a::AmbiguousQName::unambiguous(qn),
                })))
            }
            IP::ConP(c, cpi, ps) => {
                let pi = info_of(self, cpi.info);
                if cpi.record {
                    let q = match &pi.origin {
                        PatOrigin::PatOWild => Some(a::Pattern::WildP(Box::new(pat_no_range()))),
                        PatOrigin::PatOAbsurd => Some(a::Pattern::AbsurdP(Box::new(pat_no_range()))),
                        PatOrigin::PatOVar(x) if keep_vars => {
                            let n = self.fresh_name(agda_utils::resolve(*x));
                            Some(a::Pattern::VarP(Box::new(a::mk_bind_name(n))))
                        }
                        _ => None,
                    };
                    if let Some(q) = q {
                        return self.add_as_bindings(&pi.as_names, q);
                    }
                }
                let q = self.reify_con_p(*c, cpi, &pi.origin, ps, d)?;
                self.add_as_bindings(&pi.as_names, q)
            }
            IP::DefP(..) => Err(ni("reifying a higher-inductive (DefP) pattern")),
            IP::IApplyP(..) => Err(ni("reifying a path (IApplyP) pattern")),
        }
    }

    /// `reifyVarP x`: the clause context's name, but spelled with the
    /// pattern variable's own name ("Restore original pattern name.
    /// AbstractToConcrete picks unique names.").
    fn reify_var_p(&mut self, x: &crate::syntax_internal::DBPatVar) -> TCM<a::Pattern> {
        let n = self
            .name_of_bv(x.index)
            .ok_or_else(|| ni("a pattern variable outside the clause context"))?;
        let y = agda_utils::resolve(x.name);
        if y == "_" || n.concrete.to_string() == "()" {
            return Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(n))));
        }
        let mut n = n;
        n.concrete = agda_syntax::concrete::name::simple_name(y);
        Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(n))))
    }

    /// `reifyDotP keepVars o v`.
    fn reify_dot_p(
        &mut self,
        keep_vars: bool,
        o: &crate::syntax_internal::PatOrigin,
        v: TermId,
        d: u32,
    ) -> TCM<a::Pattern> {
        use crate::syntax_internal::PatOrigin;
        match o {
            // `PatOVar x <- o, keepVars -> A.VarP (mkBindName x)`: the user's
            // own name, in scope.
            PatOrigin::PatOVar(x) | PatOrigin::PatOSplitArg(x) if keep_vars => {
                let n = self.fresh_name(agda_utils::resolve(*x));
                Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(n))))
            }
            _ => {
                let e = self.reify_term(true, v, d + 1)?;
                Ok(a::Pattern::DotP(Box::new(a::pat::DotP {
                    info: agda_syntax::info::pat_no_range(),
                    expr: e,
                })))
            }
        }
    }

    /// `reifyConP c cpi ps`, then `tryRecPFromConP`.
    fn reify_con_p(
        &mut self,
        c: crate::syntax_internal::ConHeadId,
        cpi: &crate::syntax_internal::ConPatternInfo,
        origin: &crate::syntax_internal::PatOrigin,
        ps: &[NamedArg<crate::syntax_internal::DeBruijnPattern>],
        d: u32,
    ) -> TCM<a::Pattern> {
        use crate::syntax_internal::PatOrigin;
        use agda_syntax::common::ConOrigin;
        // `fromConPatternInfo`.
        let co = match origin {
            PatOrigin::PatOSplit => ConOrigin::ConOSplit,
            PatOrigin::PatOCon | PatOrigin::PatOLit => ConOrigin::ConOCon,
            PatOrigin::PatORec => ConOrigin::ConORec,
            _ => ConOrigin::ConOSystem,
        };
        let x = self.tc.st.terms.con_head(c).name;
        let def = self.definition(x)?;
        if !def.display.is_empty() {
            return Err(ni("reifying a constructor pattern with a display form"));
        }
        let data = match &def.the_def {
            Defn::Constructor(cd) => cd.data_name,
            _ => return Err(ni("reifying a constructor pattern whose definition is not one")),
        };
        // `tryRecPFromConP`: a record with no named constructor, or a pattern
        // the user wrote as a record pattern, prints as `record { … }`.
        let rec_fields: Option<Vec<agda_syntax::common::Arg<crate::syntax_internal::QNameId>>> =
            match self.definition(data)?.the_def {
                Defn::Record(ref r) if !r.named_con || co == ConOrigin::ConORec => Some(r.fields.to_vec()),
                _ => None,
            };
        let ci = agda_syntax::info::ConPatInfo {
            origin: co,
            info: agda_syntax::info::pat_no_range(),
            lazy: if cpi.lazy {
                agda_syntax::info::ConPatLazy::ConPatLazy
            } else {
                agda_syntax::info::ConPatLazy::ConPatEager
            },
        };
        // `tryRecPFromConP =<< do A.ConP ci (unambiguous (conName c)) <$>
        // reifyPatterns ps`.
        if let Some(fs) = rec_fields {
            let args = self.reify_patterns(ps, d + 1)?;
            // `unless (length fs == length ps) __IMPOSSIBLE__`.
            if fs.len() != args.len() {
                return crate::monad::base::impossible();
            }
            // `A.RecP empty ci $ zipWith' mkFA fs ps`, `mkFA ax nap =
            // FieldAssignment (unDom ax) (namedArg nap)`: every field, its
            // argument's hiding and name dropped.
            let fields = fs
                .iter()
                .zip(args)
                .map(|(f, np)| agda_syntax::concrete::FieldAssignment {
                    name: self.tc.st.terms.qname(f.thing).name.concrete.clone(),
                    expr: np.thing.thing,
                })
                .collect();
            return Ok(a::Pattern::RecP(Box::new(a::pat::RecP {
                kw: Default::default(),
                info: ci,
                fields,
            })));
        }
        let qx = self.tc.st.terms.qname(x).clone();
        self.check_display_origin(&qx)?;
        let args = self.reify_patterns(ps, d + 1)?;
        Ok(a::Pattern::ConP(Box::new(a::pat::ConP {
            info: ci,
            name: a::AmbiguousQName::unambiguous(qx),
            args: args.into_boxed_slice(),
        })))
    }

    /// `addAsBindings xs p = foldr (fmap . AsP patNoRange . mkBindName) p xs`.
    fn add_as_bindings(&mut self, xs: &[agda_utils::Symbol], p: a::Pattern) -> TCM<a::Pattern> {
        let mut p = p;
        for x in xs.iter().rev() {
            let n = self.fresh_name(agda_utils::resolve(*x));
            p = a::Pattern::AsP(Box::new(a::pat::AsP {
                info: agda_syntax::info::pat_no_range(),
                name: a::mk_bind_name(n),
                pattern: p,
            }));
        }
        Ok(p)
    }
}

/// `A.LitP empty l`.
fn lit_p(l: Literal) -> a::Pattern {
    a::Pattern::LitP(Box::new(a::pat::LitP {
        info: agda_syntax::info::pat_no_range(),
        literal: l,
    }))
}

/// An elimination with an optional argument name (`Elim' (Named_ a)`).
#[derive(Clone)]
struct NElim {
    elim: Elim,
    name: Option<agda_syntax::common::NamedName>,
}

/// `discontiguous`: a hidden argument the conversion checker forced into view.
fn discontiguous(terms: &crate::syntax_internal::Terms, es: &[Elim]) -> bool {
    es.iter().any(|e| match e {
        Elim::Apply(info, _) => {
            let ai = terms.arg_info(*info);
            ai.hiding != Hiding::NotHidden && ai.origin == Origin::ConversionFail
        }
        _ => false,
    })
}

/// `isSelf`: the record's own `self` variable, inside its definition.
fn is_self(e: &a::Expr) -> bool {
    matches!(e, a::Expr::Var(n) if n.is_record_name)
}

fn arg_name_of(s: agda_utils::Symbol) -> agda_syntax::common::ArgName {
    agda_syntax::common::string_to_arg_name(&agda_utils::resolve(s))
}

/// `A.App defaultAppInfo_ f a`.
pub fn app(f: a::Expr, arg: NamedArg<a::Expr>) -> a::Expr {
    a::Expr::App(Box::new(expr::App {
        info: default_app_info_(),
        fun: f,
        arg,
    }))
}

/// `defaultNamedArg`.
pub fn default_named(e: a::Expr) -> NamedArg<a::Expr> {
    agda_syntax::common::default_named_arg(e)
}

/// `underscore` at `A.Expr`: `A.Underscore emptyMetaInfo`.
pub fn underscore() -> a::Expr {
    a::Expr::Underscore(Box::new(MetaInfo::empty()))
}

/// `A.Lit empty l`.
pub fn lit(l: Literal) -> a::Expr {
    a::Expr::Lit(Box::new(expr::Lit {
        info: expr_no_range(),
        literal: l,
    }))
}
