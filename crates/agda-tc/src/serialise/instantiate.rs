//! `instantiateFull'` over what an interface image holds.
//!
//! `buildInterface` ends with
//!
//! ```haskell
//! !i <- ifM (optSaveMetas <$> pragmaOptions) (return i)
//!         (… liftReduce $ instantiateFull' i)
//! ```
//!
//! (`Interaction/Imports.hs:1708-1712`): every solved metavariable in the
//! interface is replaced by its solution before it is serialised, because a
//! `MetaId` names a slot in the *writing* run's meta store and means nothing
//! to a run that imports the interface.  `--save-metas` is not in this port's
//! option set, so the `else` branch is the only one.
//!
//! # Deviation from the Haskell original
//!
//! Upstream rewrites the interface it is about to write.  Here the live
//! definitions belong to a `TCState` that goes on checking the rest of the
//! cone, and replacing their terms would change the handles later checks
//! compare; so this builds instantiated **copies**, allocated in the
//! persistent tier, and the encoder is handed the copies.  The case trees a
//! copy's `funCompiled` names are copied too and served through [`Overlay`],
//! keyed by the original `CCId`, so the copy and the original agree on which
//! tree is whose.
//!
//! What this walks is exactly what [`super::defs::roots`] collects -- the
//! type, the display forms, the clauses (telescope, patterns, body, type), the
//! compiled case trees, the inversion maps (`funInv` / `primInv`), a data
//! type's sort and a record's telescope -- so a
//! metavariable left anywhere the encoder looks is one this missed, and the
//! encoder's own check (`encode_module_with`) then writes the image as not
//! importable rather than writing a dangling `MetaId`.

use super::CcSource;
use crate::compiled_clause::CompiledClauses;
use crate::meta_vars::instantiate_full::{
    instantiate_full, instantiate_full_tele, instantiate_full_type,
};
use crate::monad::base::{Tc, TCM};
use crate::monad::state::{CCId, Definition, Defn, TCState};
use crate::syntax_internal::{Clause, Pattern, Telescope, TermId, Type};
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// Instantiated copies of some definitions and of the case trees they name.
#[derive(Default)]
pub struct Instantiated {
    pub defs: Vec<Definition>,
    pub trees: FxHashMap<CCId, Rc<CompiledClauses>>,
    /// The module's own display forms (`TCState::module_display_forms`),
    /// instantiated, with the heads of its `DISPLAY` pragmas that made none;
    /// `None` when nobody asked ([`display_forms`]).
    pub display_forms: Option<ModuleDisplayForms>,
}

/// What `TCState::module_display_forms` returns.
pub type ModuleDisplayForms = (
    Vec<(crate::syntax_internal::QNameId, bool, crate::monad::state::LocalDisplayForm)>,
    Vec<crate::syntax_internal::QNameId>,
);

/// The state's case trees, with the instantiated copies in front.
pub struct Overlay<'a> {
    pub base: &'a TCState,
    pub trees: &'a FxHashMap<CCId, Rc<CompiledClauses>>,
}

impl CcSource for Overlay<'_> {
    fn cc_tree(&self, id: CCId) -> Option<Rc<CompiledClauses>> {
        self.trees
            .get(&id)
            .cloned()
            .or_else(|| self.base.cc_tree(id))
    }
}

fn term(tc: &mut Tc<'_>, t: TermId) -> TCM<TermId> {
    let u = instantiate_full(tc, t)?;
    Ok(tc.st.terms.promote(u).get())
}

fn ty(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    let b = instantiate_full_type(tc, a)?;
    Ok(tc.st.terms.promote_ty(b).get())
}

fn tele(tc: &mut Tc<'_>, t: &Telescope) -> TCM<Telescope> {
    let mut u = instantiate_full_tele(tc, t)?;
    crate::promote_state::tele(&mut tc.st.terms, &mut u);
    Ok(u)
}

fn pattern<X>(tc: &mut Tc<'_>, root: &mut Pattern<X>) -> TCM<()> {
    let mut stack: Vec<&mut Pattern<X>> = vec![root];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
            Pattern::DotP(_, u) => *u = term(tc, *u)?,
            Pattern::IApplyP(_, x, y, _) => {
                *x = term(tc, *x)?;
                *y = term(tc, *y)?;
            }
            Pattern::ConP(_, ci, args) => {
                if let Some(a) = ci.ty.as_mut() {
                    a.thing = ty(tc, a.thing)?;
                }
                for a in args.iter_mut() {
                    stack.push(&mut a.thing.thing);
                }
            }
            Pattern::DefP(_, _, args) => {
                for a in args.iter_mut() {
                    stack.push(&mut a.thing.thing);
                }
            }
        }
    }
    Ok(())
}

fn clause(tc: &mut Tc<'_>, c: &mut Clause) -> TCM<()> {
    c.tel = tele(tc, &c.tel)?;
    for p in c.named_pats.iter_mut() {
        pattern(tc, &mut p.thing.thing)?;
    }
    if let Some(b) = c.body {
        c.body = Some(term(tc, b)?);
    }
    if let Some(a) = c.ty.as_mut() {
        a.thing = ty(tc, a.thing)?;
    }
    Ok(())
}

/// `instance InstantiateFull FunctionInverse` (via `Inverse'`'s `Traversable`):
/// the clauses of every head in the inversion map.  An inverse is built from
/// the clauses as `checkInjectivity` saw them, so it can still hold a meta the
/// definition's own clauses no longer do; left alone, that meta made every
/// image with an injective function (`Agda.Builtin.Nat`'s `_+_`, ...)
/// unimportable.  `TermHead` holds no term.
fn inverse(
    tc: &mut Tc<'_>,
    inv: &crate::injectivity::FunctionInverse,
) -> TCM<crate::injectivity::FunctionInverse> {
    use crate::injectivity::FunctionInverse;
    Ok(match inv {
        FunctionInverse::NotInjective => FunctionInverse::NotInjective,
        FunctionInverse::Inverse(m) => {
            let mut out = Vec::with_capacity(m.len());
            for (h, cs) in m.iter() {
                out.push((h.clone(), clauses(tc, cs)?.into_vec()));
            }
            FunctionInverse::Inverse(Rc::new(out))
        }
    })
}

fn clauses(tc: &mut Tc<'_>, cs: &[Clause]) -> TCM<Box<[Clause]>> {
    let mut v: Vec<Clause> = cs.to_vec();
    for c in &mut v {
        clause(tc, c)?;
    }
    Ok(v.into_boxed_slice())
}

fn tree(
    tc: &mut Tc<'_>,
    id: CCId,
    out: &mut FxHashMap<CCId, Rc<CompiledClauses>>,
) -> TCM<()> {
    if out.contains_key(&id) {
        return Ok(());
    }
    let Some(orig) = tc.st.cc_tree(id) else {
        // The encoder refuses a missing tree by name; nothing to copy.
        return Ok(());
    };
    let mut t: CompiledClauses = (*orig).clone();
    let mut stack: Vec<&mut CompiledClauses> = vec![&mut t];
    while let Some(c) = stack.pop() {
        match c {
            CompiledClauses::Done(d) => d.body = term(tc, d.body)?,
            CompiledClauses::Fail(_) => {}
            CompiledClauses::Case(_, bs) => {
                let bs = &mut **bs;
                for (_, w) in bs.con_branches.iter_mut() {
                    stack.push(&mut w.content);
                }
                if let Some(e) = bs.eta_branch.as_mut() {
                    stack.push(&mut e.1.content);
                }
                for (_, c) in bs.lit_branches.iter_mut() {
                    stack.push(c);
                }
                if let Some(c) = bs.catchall_branch.as_mut() {
                    stack.push(&mut **c);
                }
            }
        }
    }
    out.insert(id, Rc::new(t));
    Ok(())
}

fn defn(
    tc: &mut Tc<'_>,
    d: &mut Defn,
    trees: &mut FxHashMap<CCId, Rc<CompiledClauses>>,
) -> TCM<()> {
    let mut d = d;
    loop {
        match d {
            Defn::AbstractDefn(inner) => {
                d = &mut **inner;
                continue;
            }
            Defn::Function(f) => {
                f.clauses = clauses(tc, &f.clauses)?;
                f.inv = inverse(tc, &f.inv)?;
                if let Some(id) = f.compiled {
                    tree(tc, id, trees)?;
                }
            }
            Defn::Primitive(p) => {
                p.clauses = clauses(tc, &p.clauses)?;
                p.inv = inverse(tc, &p.inv)?;
                if let Some(id) = p.compiled {
                    tree(tc, id, trees)?;
                }
            }
            Defn::Datatype(dt) => {
                if let Some(c) = dt.clause.as_mut() {
                    clause(tc, c)?;
                }
                let s = ty(tc, dt.sort.get())?;
                dt.sort = tc.st.terms.promote_ty(s);
            }
            Defn::Record(r) => {
                if let Some(c) = r.clause.as_mut() {
                    clause(tc, c)?;
                }
                r.tel = tele(tc, &r.tel)?;
            }
            Defn::Axiom { .. }
            | Defn::DataOrRecSig { .. }
            | Defn::GeneralizableVar { .. }
            | Defn::Constructor(_) => {}
        }
        return Ok(());
    }
}

/// Instantiated copies of `defs` (cloned out of `st` by the caller).
///
/// # Errors
///
/// Whatever `instantiateFull` raises; the caller then writes nothing.
pub fn definitions(st: &mut TCState, defs: Vec<Definition>) -> TCM<Instantiated> {
    let mut out = Instantiated::default();
    let mut tc = Tc::new(st);
    for mut d in defs {
        let t = ty(&mut tc, d.ty.get())?;
        d.ty = tc.st.terms.promote_ty(t);
        for df in d.display.iter_mut() {
            for p in df.pats.iter_mut() {
                let u = term(&mut tc, p.get())?;
                *p = tc.st.terms.promote(u);
            }
            let u = term(&mut tc, df.rhs.get())?;
            df.rhs = tc.st.terms.promote(u);
        }
        defn(&mut tc, &mut d.the_def, &mut out.trees)?;
        out.defs.push(d);
    }
    Ok(out)
}

/// `instantiateFull' display` of `instance InstantiateFull Interface`
/// (`TypeChecking/Reduce.hs:1926`): the module's own display forms, as
/// [`definitions`] instantiates a definition's `defDisplay`.  A module
/// application's forms (`addDisplayForms`) hold the application's arguments,
/// which can be metavariables solved after the application was checked
/// (`module Bwd = ElimR P Q …` with its implicit arguments); written as they
/// were, they made the image unimportable.
///
/// # Errors
///
/// Whatever `instantiateFull` raises.
pub fn display_forms(st: &mut TCState, forms: ModuleDisplayForms) -> TCM<ModuleDisplayForms> {
    let (mut forms, failed) = forms;
    let mut tc = Tc::new(st);
    for (_, _, df) in forms.iter_mut() {
        for p in df.pats.iter_mut() {
            *p = term(&mut tc, *p)?;
        }
        df.rhs = term(&mut tc, df.rhs)?;
    }
    Ok((forms, failed))
}

/// An instantiated copy of a section telescope.
///
/// # Errors
///
/// Whatever `instantiateFull` raises.
pub fn telescope(st: &mut TCState, t: &Telescope) -> TCM<Telescope> {
    let mut tc = Tc::new(st);
    tele(&mut tc, t)
}

/// An instantiated copy of a builtin binding.
///
/// # Errors
///
/// Whatever `instantiateFull` raises.
pub fn builtin(
    st: &mut TCState,
    b: crate::monad::builtin::Builtin,
) -> TCM<crate::monad::builtin::Builtin> {
    use crate::monad::builtin::Builtin;
    Ok(match b {
        Builtin::Builtin(t) => {
            let mut tc = Tc::new(st);
            let u = term(&mut tc, t.get())?;
            Builtin::Builtin(tc.st.terms.promote(u))
        }
        other => other,
    })
}
