//! The type-builder DSL: `Agda.TypeChecking.Primitive.Base`'s `nPi'`/`hPi'`/
//! `pPi'`/`el'`/`<@>` combinators, in a form that survives de Bruijn
//! bookkeeping.
//!
//! # Deviation from the Haskell original
//!
//! Upstream builds these types inside `runNamesT`, a monad that hands out
//! *names* and raises every open term as it passes under a binder.  There is no
//! `NamesT` here.  Instead a bound variable is identified by its **de Bruijn
//! level** — its distance from the *outside* of the telescope, which does not
//! change as more binders are pushed — and [`Build::var`] converts a level to
//! the index that is correct at the current depth.  The invariant preserved is
//! upstream's: the handle a body closure is given denotes the same variable at
//! every depth it is used at.  What is gained is that no term is ever traversed
//! to raise it, so building a primitive's type allocates exactly the nodes the
//! type has.
//!
//! Every node is allocated in [`Tier::Scratch`], as `rules/builtin.rs`'s
//! builders do: a primitive's type is checked against the user's declaration
//! and then promoted by `add_constant`, so nothing here may be interned into
//! the persistent tier (§8 risk 1).

use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{
    Abs, ArgInfoId, Dom, Elim, LevelId, NamedNameId, PlusLevel, SortId, Tier, TermId, Type, Univ,
};
use agda_syntax::common::{self, Hiding, LensRelevance as _};

/// A term remembered with the depth it is valid at; see [`Build::open`].
#[derive(Clone, Copy, Debug)]
pub struct Open {
    term: TermId,
    depth: u32,
}

/// The builder state: the arena plus the number of binders currently in scope.
pub struct Build<'a, 'b> {
    pub tc: &'a mut Tc<'b>,
    /// How many binders the term under construction sits under.  Upstream's
    /// `NamesT` context length.
    depth: u32,
}

impl<'b> Build<'_, 'b> {
    pub fn new<'a>(tc: &'a mut Tc<'b>) -> Build<'a, 'b> {
        Build { tc, depth: 0 }
    }

    /// The current number of binders in scope; a fresh binder gets this level.
    #[must_use]
    pub fn depth(&self) -> u32 {
        self.depth
    }

    /// `Var (depth - 1 - level)`: the variable introduced by the `level`-th
    /// binder from the outside, as seen from the current depth.
    ///
    /// Panics if `level >= depth`, which would mean a body closure kept a
    /// variable from a telescope it is not inside — the one mistake this
    /// representation exists to make loud rather than silent.
    pub fn var(&mut self, level: u32) -> TermId {
        assert!(
            level < self.depth,
            "primitive type builder: de Bruijn level {level} used at depth {}",
            self.depth
        );
        let i = self.depth - 1 - level;
        self.tc.st.terms.var(Tier::Scratch, i, &[])
    }

    /// `open t`: remember a term together with the depth it is valid at, so
    /// that it can be used under further binders.  Upstream's `NamesT`
    /// `open`, which raises the term by however many binders separate the
    /// use from the `open`.
    #[must_use]
    pub fn open(&self, t: TermId) -> Open {
        Open {
            term: t,
            depth: self.depth,
        }
    }

    /// Use an [`Open`] term at the current depth: `raise (depth - opened) t`.
    ///
    /// Panics if the term was opened *deeper* than it is used, which would
    /// mean a closure leaked a term out of the binder that scopes it — the
    /// same class of mistake [`Build::var`] makes loud.
    pub fn get(&mut self, o: Open) -> TermId {
        assert!(
            o.depth <= self.depth,
            "primitive term builder: term opened at depth {} used at depth {}",
            o.depth,
            self.depth
        );
        let n = self.depth - o.depth;
        crate::substitute::raise(&mut self.tc.st.terms, Tier::Scratch, n, o.term)
    }

    /* ------------------------------------------------------------------ */
    /* sorts and types                                                     */
    /* ------------------------------------------------------------------ */

    /// `atomicLevel t`: `Max 0 [Plus 0 t]`.
    pub fn atomic_level(&mut self, t: TermId) -> LevelId {
        self.tc
            .st
            .terms
            .max_level(Tier::Scratch, 0, &[PlusLevel { n: 0, atom: t }])
    }

    /// `tmSort t = Type (atomicLevel t)`, i.e. `Set t`.
    pub fn tm_sort(&mut self, t: TermId) -> SortId {
        let l = self.atomic_level(t);
        self.tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l)
    }

    /// `tmSSort t = SSet (atomicLevel t)`.
    pub fn tm_ssort(&mut self, t: TermId) -> SortId {
        let l = self.atomic_level(t);
        self.tc.st.terms.univ_sort(Tier::Scratch, Univ::USSet, l)
    }

    /// `mkType n`: `Set n` at a closed level.
    pub fn set_at(&mut self, n: u32) -> SortId {
        let l = self.tc.st.terms.closed_level(Tier::Scratch, n);
        self.tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, l)
    }

    /// `SSet n` at a closed level.
    pub fn sset_at(&mut self, n: u32) -> SortId {
        let l = self.tc.st.terms.closed_level(Tier::Scratch, n);
        self.tc.st.terms.univ_sort(Tier::Scratch, Univ::USSet, l)
    }

    /// `sort s`: `El (univSort s) (Sort s)` — a sort used as a type.
    pub fn sort_as_type(&mut self, s: SortId) -> Type {
        let us = crate::conversion::sorts::univ_sort_of(self.tc, Tier::Scratch, s)
            .unwrap_or_else(|_| self.tc.st.terms.univ_sort_of(Tier::Scratch, s));
        let term = self.tc.st.terms.sort_term(Tier::Scratch, s);
        Type { sort: us, term }
    }

    /// `el' l a`: `El (tmSort l) a`, i.e. `a` seen as a type in `Set l`.
    pub fn el_at(&mut self, l: TermId, a: TermId) -> Type {
        let sort = self.tm_sort(l);
        Type { sort, term: a }
    }

    /// `el's l a`: `El (SSet (atomicLevel l)) a`.
    pub fn els_at(&mut self, l: TermId, a: TermId) -> Type {
        let sort = self.tm_ssort(l);
        Type { sort, term: a }
    }

    /// `els s a`: `El s a` at an explicit sort.
    pub fn el_sort(&mut self, s: SortId, a: TermId) -> Type {
        Type { sort: s, term: a }
    }

    /// `elSSet t`: `El (SSet 0) t`.
    pub fn el_sset0(&mut self, t: TermId) -> Type {
        let sort = self.sset_at(0);
        Type { sort, term: t }
    }

    /* ------------------------------------------------------------------ */
    /* application                                                         */
    /* ------------------------------------------------------------------ */

    /// `setHiding h defaultArgInfo`, optionally made irrelevant.
    pub fn info(&mut self, hiding: Hiding, irrelevant: bool) -> ArgInfoId {
        let mut i = common::default_arg_info();
        i.hiding = hiding;
        if irrelevant {
            i.set_relevance(common::irrelevant());
        }
        self.tc.st.terms.intern_arg_info(i)
    }

    fn app_with(&mut self, hiding: Hiding, irr: bool, f: TermId, x: TermId) -> TermId {
        let i = self.info(hiding, irr);
        crate::substitute::apply_elims(
            &mut self.tc.st.terms,
            Tier::Scratch,
            f,
            &[Elim::Apply(i, x)],
        )
    }

    /// `f <@> x`: apply visibly.
    pub fn app(&mut self, f: TermId, x: TermId) -> TermId {
        self.app_with(Hiding::NotHidden, false, f, x)
    }

    /// `f <#> x`: apply invisibly.
    pub fn happ(&mut self, f: TermId, x: TermId) -> TermId {
        self.app_with(Hiding::Hidden, false, f, x)
    }

    /// `f <..> x`: apply at `defaultIrrelevantArgInfo`, which is how a partial
    /// element is applied to its `IsOne` proof.
    pub fn iapp(&mut self, f: TermId, x: TermId) -> TermId {
        self.app_with(Hiding::NotHidden, true, f, x)
    }

    /// `gApply' info f x`: apply at an explicit `ArgInfo`.
    pub fn gapp(&mut self, info: ArgInfoId, f: TermId, x: TermId) -> TermId {
        crate::substitute::apply_elims(
            &mut self.tc.st.terms,
            Tier::Scratch,
            f,
            &[Elim::Apply(info, x)],
        )
    }

    /// `t <@@> (x, y, r)`: `t `applyE` [IApply x y r]`, a path applied at `r`
    /// together with its endpoints `x` and `y`.
    pub fn papp(&mut self, t: TermId, x: TermId, y: TermId, r: TermId) -> TermId {
        crate::substitute::apply_elims(
            &mut self.tc.st.terms,
            Tier::Scratch,
            t,
            &[Elim::IApply(x, y, r)],
        )
    }

    /* ------------------------------------------------------------------ */
    /* binders                                                             */
    /* ------------------------------------------------------------------ */

    /// The general `gpi`: a dependent function type whose body is built one
    /// binder deeper.  `finite` is `dIsFinite`, which is what distinguishes a
    /// `Partial` from a plain function (upstream's `toFinitePi`).
    pub fn pi_general<F>(
        &mut self,
        hiding: Hiding,
        irrelevant: bool,
        finite: bool,
        name: &str,
        dom_ty: Type,
        body: F,
    ) -> TCM<Type>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<Type>,
    {
        let info = self.info(hiding, irrelevant);
        let dom = self.tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: finite,
                tactic: None,
                sort: Some(dom_ty.sort),
                value: dom_ty.term,
            },
        );
        let level = self.depth;
        let sym = agda_utils::intern(name);
        let cod = {
            let mut inner = Build {
                tc: self.tc,
                depth: level + 1,
            };
            body(&mut inner, level)?
        };
        let cod_sort = Abs::abs(sym, cod.sort);
        let s = crate::conversion::sorts::pi_sort_of(self.tc, Tier::Scratch, dom_ty.sort, cod_sort)
            .unwrap_or_else(|_| {
                self.tc
                    .st
                    .terms
                    .pi_sort(Tier::Scratch, dom, dom_ty.sort, cod_sort)
            });
        let term = self.tc.st.terms.pi(Tier::Scratch, dom, Abs::abs(sym, cod));
        Ok(Type { sort: s, term })
    }

    /// `nPi' s a b`: a visible dependent function.
    pub fn npi<F>(&mut self, name: &str, dom: Type, body: F) -> TCM<Type>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<Type>,
    {
        self.pi_general(Hiding::NotHidden, false, false, name, dom, body)
    }

    /// `hPi' s a b`: a hidden dependent function.
    pub fn hpi<F>(&mut self, name: &str, dom: Type, body: F) -> TCM<Type>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<Type>,
    {
        self.pi_general(Hiding::Hidden, false, false, name, dom, body)
    }

    /// `a --> b`: a non-dependent function type.  `NoAbs`, as `garr` builds.
    pub fn arrow(&mut self, a: Type, b: Type) -> Type {
        let info = self.info(Hiding::NotHidden, false);
        let dom = self.tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        );
        let s = crate::conversion::sorts::fun_sort_of(self.tc, Tier::Scratch, a.sort, b.sort)
            .unwrap_or_else(|_| self.tc.st.terms.fun_sort(Tier::Scratch, a.sort, b.sort));
        let term = self.tc.st.terms.pi(
            Tier::Scratch,
            dom,
            Abs::no_abs(agda_utils::intern("_"), b),
        );
        Type { sort: s, term }
    }

    /// `lam "x" f`: a visible lambda whose body is built one binder deeper.
    pub fn lam<F>(&mut self, name: &str, body: F) -> TCM<TermId>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<TermId>,
    {
        self.lam_general(Hiding::NotHidden, false, name, body)
    }

    /// `glam (setHiding Hidden defaultArgInfo) n f`: a hidden lambda.
    pub fn hlam<F>(&mut self, name: &str, body: F) -> TCM<TermId>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<TermId>,
    {
        self.lam_general(Hiding::Hidden, false, name, body)
    }

    /// `ilam "o" f`: an *irrelevant* lambda, the shape of a partial element.
    pub fn ilam<F>(&mut self, name: &str, body: F) -> TCM<TermId>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<TermId>,
    {
        self.lam_general(Hiding::NotHidden, true, name, body)
    }

    /// `glam info n f`: a lambda at an explicit `ArgInfo` and binder name.
    pub fn lam_info<F>(&mut self, info: ArgInfoId, name: agda_utils::Symbol, body: F) -> TCM<TermId>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<TermId>,
    {
        let level = self.depth;
        let b = {
            let mut inner = Build {
                tc: self.tc,
                depth: level + 1,
            };
            body(&mut inner, level)?
        };
        Ok(self.tc.st.terms.lam(Tier::Scratch, info, Abs::abs(name, b)))
    }

    fn lam_general<F>(
        &mut self,
        hiding: Hiding,
        irrelevant: bool,
        name: &str,
        body: F,
    ) -> TCM<TermId>
    where
        F: FnOnce(&mut Build<'_, 'b>, u32) -> TCM<TermId>,
    {
        let info = self.info(hiding, irrelevant);
        let level = self.depth;
        let sym = agda_utils::intern(name);
        let b = {
            let mut inner = Build {
                tc: self.tc,
                depth: level + 1,
            };
            body(&mut inner, level)?
        };
        Ok(self.tc.st.terms.lam(Tier::Scratch, info, Abs::abs(sym, b)))
    }
}

/* -------------------------------------------------------------------------- */
/* Builtin Sigma                                                              */
/* -------------------------------------------------------------------------- */

/// `SigmaKit` (`Primitive/Base.hs`).
///
/// ```haskell
/// data SigmaKit = SigmaKit
///   { sigmaName :: QName
///   , sigmaCon  :: ConHead
///   , sigmaFst  :: QName
///   , sigmaSnd  :: QName
///   }
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SigmaKit {
    pub name: crate::syntax_internal::QNameId,
    pub con: crate::syntax_internal::ConHeadId,
    pub fst: crate::syntax_internal::QNameId,
    pub snd: crate::syntax_internal::QNameId,
}

/// `getSigmaKit`.
///
/// ```haskell
/// getSigmaKit = do
///   ms <- getBuiltinName' builtinSigma
///   case ms of
///     Nothing -> return Nothing
///     Just sigma -> do
///       def <- theDef <$> getConstInfo sigma
///       case def of
///         Record { recFields = [fst,snd], recConHead = con } ->
///           return . Just $ SigmaKit{ sigmaName = sigma, sigmaCon = con
///                                   , sigmaFst = unDom fst, sigmaSnd = unDom snd }
///         _ -> __IMPOSSIBLE__  -- This invariant is ensured in bindBuiltinSigma
/// ```
///
/// # The `__IMPOSSIBLE__` is upstream's, and it is earned here too
///
/// The two-field shape this reads without checking is established by
/// [`crate::rules::builtin::bind_builtin_sigma`], which is the **only** writer
/// of `BUILTIN SIGMA` and which refuses anything else — including, and this is
/// the reason that hook exists, a record whose two fields are in the other
/// order.  `Nothing` is the pragma never having run, which is a user-visible
/// state and so is a plain `None` rather than an error.
pub fn get_sigma_kit(tc: &Tc<'_>) -> TCM<Option<SigmaKit>> {
    use crate::monad::state::Defn;
    let Some(sigma) = crate::monad::builtin::get_builtin_name(tc.st, agda_syntax::builtin::BuiltinId::BuiltinSigma)
    else {
        return Ok(None);
    };
    let Some(d) = tc.st.def_id(sigma) else {
        return crate::monad::base::impossible();
    };
    match tc.st.definition(d).map(|def| &def.the_def) {
        Some(Defn::Record(r)) if r.fields.len() == 2 => Ok(Some(SigmaKit {
            name: sigma,
            con: r.con_head,
            fst: r.fields[0].thing,
            snd: r.fields[1].thing,
        })),
        _ => crate::monad::base::impossible(),
    }
}
