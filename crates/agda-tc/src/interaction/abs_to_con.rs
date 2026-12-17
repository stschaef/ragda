//! Mirrors `Agda.Syntax.Translation.AbstractToConcrete`, the expression
//! fragment: abstract syntax back to concrete syntax, choosing how each name
//! is spelled in the scope it is printed in.
//!
//! # What is ported
//!
//! `makeEnv`, the name machinery (`lookupQName`, `toConcreteName`,
//! `chooseName`, `bindName`, `pickConcreteName`), bracketing, and the
//! `ToConcrete A.Expr` cases a reified goal type can contain: variables,
//! definitions with their suffix, projections, constructors, literals, metas
//! (`?n`, `_n`), applications with operator-application recovery
//! (`tryToRecoverOpApp`) and natural-number recovery
//! (`tryToRecoverNatural`), overloaded-literal folding, lambdas (with the
//! inserted hidden binders dropped, `lamView`), `Pi` (merged telescopes,
//! `makePi`), `Fun`, `.e` and `DontCare`.
//! Pattern-synonym folding (`tryToRecoverPatternSyn`, `tryToRecoverPatternSynP`)
//! is ported for the synonyms the caller hands [`AbsToCon::set_pattern_syns`].
//!
//! # What refuses
//!
//! Everything else raises [`TCErr::NotImplemented`]: `let`, record
//! expressions, extended lambdas, `with` applications, reflection keywords,
//! and sections recovered from inserted lambdas.
//!
//! # Deviation from the Haskell original
//!
//! `AbsToConT m = ReaderT Env m` is a struct with the `Env` as fields and the
//! reader's `local` done by save-and-restore around each call.
//! `stConcreteNames`, which upstream keeps in the `TCState`, is
//! [`AbsToCon::concrete_names`]; the caller keeps it alive for as long as one
//! `TCState` would.

use agda_syntax::abstract_syntax::{self as a, name::Name as AName, QName as AQName};
use agda_syntax::common::Aspects;
use agda_syntax::common::aspect::{Induction as AspInduction, NameKind};
use agda_syntax::common::{no_placeholder, MaybePlaceholder, PositionInName};
use agda_syntax::common::{Arg, Hiding, LensHiding, NameId, Named, NamedArg, Origin};
use agda_syntax::concrete::{self as c, name::Name as CName, name::QName as CQName};
use agda_syntax::fixity::{self as fx, Fixity, Precedence, PrecedenceStack};
use agda_syntax::literal::Literal;
use agda_syntax::position::{HasRange, Range};
use agda_syntax::scope::base::{AllowAmbiguousNames, ScopeInfo};
use agda_utils::List1;
use rustc_hash::{FxHashMap, FxHashSet};

thread_local! {
    static UNPICKED_CLASH: std::cell::RefCell<Vec<NameId>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Set while [`AbsToCon::to_concrete_binder_name`] runs.
    static BINDING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The taken variables that, since the last call, were spelled like a
/// variable `chooseName` (`AbstractToConcrete.hs:431`) chose a name for
/// while they themselves had no picked concrete name.  Upstream's
/// `takenNames` holds only *picked* names, read from the session-wide
/// `stConcreteNames`, so what it chooses there depends on what upstream
/// printed earlier, which this port's printers do not reproduce; a caller
/// that sees such a variable printed after all refuses.  Resets the list.
pub fn take_unpicked_clash() -> Vec<NameId> {
    UNPICKED_CLASH.with(|c| std::mem::take(&mut *c.borrow_mut()))
}

use crate::monad::base::{TCErr, TCM};

fn ni(what: &'static str) -> TCErr {
    TCErr::NotImplemented(what)
}

/// How deep [`AbsToCon`] recurses before refusing.
const MAX_DEPTH: u32 = 400;

/// The builtins `makeEnv` records (`builtinFromNat`, `builtinFromString`,
/// `builtinFromNeg`, `builtinZero`, `builtinSuc`), as the names they are
/// bound to, filled in by the caller.
#[derive(Clone, Debug, Default)]
pub struct A2cBuiltins<'s> {
    pub from_nat: Option<AQName>,
    pub from_string: Option<AQName>,
    pub from_neg: Option<AQName>,
    pub zero: Option<AQName>,
    pub suc: Option<AQName>,
    /// The six primitive sort names (`SortKit`), which a reified `Sort`
    /// prints with (`reifySort`); see [`AbsToCon::sort_name_site`].
    pub sorts: Vec<AQName>,
    /// ragda's `--rich-messages` only: the signature, for the kind of a
    /// printed defined name ([`AbsToCon::rich_aspects`]).  `None` otherwise.
    pub state: Option<NameKinds<'s>>,
}

impl A2cBuiltins<'_> {
    /// The builtins without [`A2cBuiltins::state`], for a caller that
    /// changes the state while it holds them.
    pub fn without_state(self) -> A2cBuiltins<'static> {
        A2cBuiltins {
            from_nat: self.from_nat,
            from_string: self.from_string,
            from_neg: self.from_neg,
            zero: self.zero,
            suc: self.suc,
            sorts: self.sorts,
            state: None,
        }
    }
}

/// The state [`A2cBuiltins::state`] reads a defined name's kind from.
#[derive(Clone, Copy)]
pub struct NameKinds<'s>(pub &'s crate::monad::state::TCState);

impl std::fmt::Debug for NameKinds<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("NameKinds")
    }
}

impl NameKinds<'_> {
    /// `defnToNameKind` of `q`'s definition, if the signature has it.
    pub fn kind_of(&self, q: &AQName) -> Option<NameKind> {
        let st = self.0;
        let id = st.terms.lookup_qname(q)?;
        let def = st.definition(st.def_id(id)?)?;
        Some(crate::interaction::highlighting::defn_to_name_kind_st(st, &def.the_def))
    }
}

/// `Env` plus `stConcreteNames`.
pub struct AbsToCon<'n> {
    /// `takenVarNames`.
    taken_var_names: Vec<AName>,
    /// `takenDefNames`, as the raw spellings of the name parts.
    taken_def_names: FxHashSet<String>,
    /// `currentScope`, except for its locals and precedence, kept apart
    /// because `addBinding` and `withPrecedence` change them.
    scope: std::rc::Rc<ScopeInfo>,
    /// `scopeLocals` of `currentScope`, innermost first.
    locals: Vec<(CName, AName)>,
    /// `scopePrecedence` of `currentScope`.
    prec: PrecedenceStack,
    builtins: A2cBuiltins<'n>,
    /// `preserveIIds`.
    pub preserve_iids: bool,
    /// `getAllPatternSyns`, filtered and ordered for `recoverPatternSyn`
    /// ([`AbsToCon::set_pattern_syns`]); empty unless the caller set them.
    pattern_syns: std::rc::Rc<Vec<(AQName, a::PatternSynDefn, usize)>>,
    /// `foldPatternSynonyms`: off under `dontFoldPatternSynonyms`.
    pub fold_pattern_synonyms: bool,
    /// `optHiddenArgumentPuns`: `{x}` is printed `{(x)}` (`avoidPun`).
    pub hidden_argument_puns: bool,
    /// Subtracted from a meta's number when it is printed.  Upstream's
    /// `MetaId` counts per module from 0; this port's meta store spans the
    /// import cone (`DisplaySites::meta_base`).
    pub meta_base: u64,
    /// Refuse to print a metavariable.  Error rendering sets it: this port's
    /// meta numbering is not known to agree with upstream's, so a printed
    /// `_N` could be a wrong number.
    pub refuse_metas: bool,
    unicode: bool,
    /// `stConcreteNames`.
    pub concrete_names: &'n mut FxHashMap<NameId, Vec<CName>>,
    depth: u32,
    /// `unqualifyOutOfScopeNames`.
    unqualify_out_of_scope: bool,
    /// The extended lambda whose clauses are being printed: its name heads
    /// each clause's left-hand side and is removed again (`removeApp`), so
    /// it is spelled as it stands rather than refused as a generated name.
    ext_lam_heads: Vec<NameId>,
    /// The module each source file holds (`rangeFileName`), for the
    /// definition sites `nameAspects` attaches to a printed name.  `None`:
    /// the names are printed without aspects, which only an annotated
    /// rendering (an Emacs info buffer) could tell apart.
    pub def_site_files: Option<DefSiteFiles>,
}

/// The note [`unknown_def_site`] puts on a region: a defined name printed
/// without the definition site upstream gives it, because this port does
/// not know which copy of the name (the original or a renaming) upstream's
/// term carries, or the interface lost the site.  The interaction layer
/// refuses an info buffer carrying it rather than show a region with a
/// missing click target.
pub const UNKNOWN_DEF_SITE_NOTE: &str = "ragda: definition site not known";

/// Mark `a` with [`UNKNOWN_DEF_SITE_NOTE`].
fn unknown_def_site(mut a: Aspects) -> Aspects {
    a.note = UNKNOWN_DEF_SITE_NOTE.to_owned();
    a
}

/// See [`AbsToCon::def_site_files`].
pub type DefSiteFiles = std::rc::Rc<
    Vec<(
        agda_utils::AbsolutePath,
        agda_syntax::top_level_module_name::TopLevelModuleName<()>,
    )>,
>;

thread_local! {
    static MESSAGE_DEF_SITE_FILES: std::cell::RefCell<Option<DefSiteFiles>> =
        const { std::cell::RefCell::new(None) };
}

/// The [`AbsToCon::def_site_files`] the printers of diagnostics use, so that
/// the names in an error or a warning carry `nameAspects`' regions, as
/// upstream's info buffer shows them; set by the loader for the load's files.
pub fn set_message_def_site_files(f: Option<DefSiteFiles>) {
    MESSAGE_DEF_SITE_FILES.with(|x| *x.borrow_mut() = f);
}

/// See [`set_message_def_site_files`].
pub fn message_def_site_files() -> Option<DefSiteFiles> {
    MESSAGE_DEF_SITE_FILES.with(|x| x.borrow().clone())
}

/// `definedAt doc r` (`Common/Pretty.hs:337`), the module of `r`'s file
/// looked up in [`message_def_site_files`] when the range does not name it.
pub fn message_defined_at(doc: agda_syntax::common::pretty::Doc, r: &Range) -> agda_syntax::common::pretty::Doc {
    defined_at_in(doc, r, message_def_site_files().as_ref())
}

/// `definedAt doc r`, the module of `r`'s file looked up in `files` when the
/// range does not name it.
pub fn defined_at_in(
    doc: agda_syntax::common::pretty::Doc,
    r: &Range,
    files: Option<&DefSiteFiles>,
) -> agda_syntax::common::pretty::Doc {
    let definition_site = definition_site_in(r, files);
    agda_syntax::common::pretty::annotate(Aspects { definition_site, ..Aspects::default() }, doc)
}

/// `rangeDefinitionSite r`, the module of `r`'s file looked up in `files`
/// when the range does not name it.
fn definition_site_in(r: &Range, files: Option<&DefSiteFiles>) -> Option<agda_syntax::common::aspect::DefinitionSite> {
    let module = r.file().module_name().or_else(|| {
        let p = r.file().path()?;
        files?.iter().find(|(q, _)| *q == p).map(|(_, m)| m.clone())
    });
    match (module, r.start()) {
        (Some(module), Some(start)) => Some(agda_syntax::common::aspect::DefinitionSite {
            module,
            pos: start.pos,
            here: false,
            anchor: None,
        }),
        _ => None,
    }
}

/// `knownIdent nk x c` (`AbstractToConcrete.hs:825`) of a defined name `q`
/// printed as `printed`: `nameAspects False nk q`, the binding site's
/// module looked up in [`message_def_site_files`].  A name whose binding
/// site this port does not have (one read from an interface) is printed
/// without aspects rather than without its site.
pub fn known_ident_doc(
    st: &crate::monad::state::TCState,
    q: crate::syntax_internal::QNameId,
    nk: NameKind,
    printed: agda_syntax::common::pretty::Doc,
) -> agda_syntax::common::pretty::Doc {
    let files = message_def_site_files();
    let r = &st.terms.qname(q).name.binding_site;
    let Some(definition_site) = files.as_ref().and_then(|_| definition_site_in(r, files.as_ref())) else {
        return printed;
    };
    agda_syntax::common::pretty::annotate(
        Aspects {
            definition_site: Some(definition_site),
            token_based: agda_syntax::common::aspect::TokenBased::NotOnlyTokenBased,
            aspect: Some(agda_syntax::common::aspect::Aspect::Name(Some(nk), false)),
            ..Aspects::default()
        },
        printed,
    )
}

/// `prettyTCM x` for a defined name (`instance PrettyTCM QName`,
/// `TypeChecking/Pretty.hs:330`): `definedAt (nameBindingSite x)` of
/// `hlNameKind (defnToNameKind def)` of `printed`, the name as
/// `abstractToConcrete_` spells it.
pub fn pretty_tcm_qname(
    tc: &crate::monad::Tc<'_>,
    q: crate::syntax_internal::QNameId,
    printed: agda_syntax::common::pretty::Doc,
) -> agda_syntax::common::pretty::Doc {
    pretty_tcm_qname_st(tc.st, q, printed)
}

/// [`pretty_tcm_qname`] on a state.
pub fn pretty_tcm_qname_st(
    st: &crate::monad::state::TCState,
    q: crate::syntax_internal::QNameId,
    printed: agda_syntax::common::pretty::Doc,
) -> agda_syntax::common::pretty::Doc {
    pretty_tcm_qname_in(st, q, printed, message_def_site_files().as_ref())
}

/// [`pretty_tcm_qname_st`], the definition site's module looked up in
/// `files` ([`defined_at_in`]).
pub fn pretty_tcm_qname_in(
    st: &crate::monad::state::TCState,
    q: crate::syntax_internal::QNameId,
    printed: agda_syntax::common::pretty::Doc,
    files: Option<&DefSiteFiles>,
) -> agda_syntax::common::pretty::Doc {
    let d = match st.def_id(q).and_then(|d| st.definition(d)) {
        Some(def) => agda_syntax::common::pretty::hl_name_kind(
            crate::interaction::highlighting::defn_to_name_kind_st(st, &def.the_def),
            printed,
        ),
        None => printed,
    };
    defined_at_in(d, &st.terms.qname(q).name.binding_site, files)
}

impl<'n> AbsToCon<'n> {
    /// `makeEnv scope`, with the context's names and `stConcreteNames`
    /// supplied by the caller.
    pub fn make_env(
        scope: std::rc::Rc<ScopeInfo>,
        ctx_vars: Vec<AName>,
        builtins: A2cBuiltins<'n>,
        unicode: bool,
        concrete_names: &'n mut FxHashMap<NameId, Vec<CName>>,
    ) -> AbsToCon<'n> {
        // `builtin b`: kept only if `zero`/`suc`, or the name is in scope.
        let in_scope = |q: &Option<AQName>| q.clone().filter(|q| scope.is_name_in_scope(q));
        let builtins = A2cBuiltins {
            from_nat: in_scope(&builtins.from_nat),
            from_string: in_scope(&builtins.from_string),
            from_neg: in_scope(&builtins.from_neg),
            zero: builtins.zero,
            suc: builtins.suc,
            sorts: builtins.sorts,
            state: builtins.state,
        };
        // "pick concrete names for in-scope names now so we don't
        // accidentally shadow them".
        let locals: Vec<(CName, AName)> = scope
            .locals
            .iter()
            .map(|(y, lv)| (y.clone(), lv.var.clone()))
            .collect();
        for (y, x) in &locals {
            pick_concrete_name(concrete_names, x, y.clone());
        }
        // `defs`: the concrete names of everything in scope that is not a
        // generalisable variable.
        let mut defs = FxHashSet::default();
        let ns = scope.everything_in_scope();
        for (cname, names) in ns.names.iter() {
            if matches!(cname, CName::NoName { .. }) {
                continue;
            }
            let useful = names.iter().all(|n| {
                !matches!(
                    n.kind,
                    agda_syntax::abstract_syntax::name::KindOfName::GeneralizeName
                        | agda_syntax::abstract_syntax::name::KindOfName::DisallowedGeneralizeName
                )
            });
            if useful {
                defs.insert(parts_key(cname));
            }
        }
        AbsToCon {
            taken_var_names: ctx_vars,
            taken_def_names: defs,
            prec: scope.precedence.clone(),
            locals,
            scope,
            builtins,
            preserve_iids: false,
            pattern_syns: std::rc::Rc::new(Vec::new()),
            fold_pattern_synonyms: true,
            hidden_argument_puns: false,
            meta_base: 0,
            refuse_metas: false,
            unicode,
            concrete_names,
            depth: 0,
            unqualify_out_of_scope: false,
            ext_lam_heads: Vec::new(),
            def_site_files: None,
        }
    }

    /// `nameAspects opp nk x` of an `A.Name` (`AbstractToConcrete.hs:805`):
    /// `rangeDefinitionSite (nameBindingSite x)` with the name's aspect.
    fn name_aspects(&self, opp: bool, nk: NameKind, x: &AName) -> Aspects {
        self.name_aspects_at(opp, nk, &x.binding_site)
    }

    /// [`AbsToCon::name_aspects`] of a defined name printed as `cq`.  The
    /// signature's names lose their binding site in this port's interfaces
    /// (`serialise::tables`' `dec_name`), the scope's keep it
    /// (`serialise::scope`): a name with none is looked up in the scope
    /// under the spelling chosen for it.
    ///
    /// Deviation: where upstream's term carries a different copy of the
    /// name than the scope's — `ℕ` renamed from `Agda.Builtin.Nat`'s `Nat`
    /// by `Data.Nat.Base`, reached through `suc`'s type — upstream points
    /// at the original definition and this at the renaming; a name not in
    /// scope gets no definition site.  Serialising the signature's binding
    /// sites would remove both.
    fn def_name_aspects(&self, opp: bool, nk: NameKind, x: &AName, cq: &CQName) -> Aspects {
        if self.def_site_files.is_none() {
            return Aspects::default();
        }
        let found: Vec<agda_syntax::abstract_syntax::name::AbstractName> = self.scope.scope_lookup(cq);
        let copies = || found.iter().filter(|a| a.name.name.id == x.id);
        // Upstream's binding site is the one the term's copy of the name
        // carries, and an `open … renaming` hands out a copy whose site is
        // the renaming: a term scope checked through it points there, one
        // that came from the definition (an unfolding, a signature) points at
        // the original (`test/Fail/Issue1346`, `LiftDisplayIntermediate`:
        // both in one message).  This port's terms carry the original only,
        // so where the scope holds a renamed copy the two candidates differ
        // and which one upstream prints is not known here: no definition
        // site rather than a wrong one.
        if !x.binding_site.is_none() {
            // ragda's `--rich-messages`: the definition the term names is a
            // correct click target, whichever copy upstream would print.
            if copies().any(|a| a.name.name.binding_site != x.binding_site)
                && !agda_syntax::common::pretty::rich_messages()
            {
                if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                    eprintln!("ambiguous definition site: {} (printed {})", x.concrete, cq);
                }
                return unknown_def_site(self.name_aspects_at(opp, nk, &Range::None));
            }
            return self.name_aspects(opp, nk, x);
        }
        // A name without a binding site (from an interface): the scope's copy
        // is the definition's only when it was not renamed on the way —
        // `Common.Reflection`'s `renaming (Name to QName)`, `open
        // Agda.Primitive renaming (Set to Type)` point upstream at
        // `Agda.Builtin.Reflection`/`Agda.Primitive`, here at the renaming.
        // The spelling is the evidence available; a renaming that keeps it,
        // made in another module, is not detected.
        let renamed = cq.unqualify().to_string() != x.concrete.to_string();
        let bs = if renamed {
            Range::None
        } else {
            copies().next().map(|a| a.name.name.binding_site.clone()).unwrap_or(Range::None)
        };
        let asp = self.name_aspects_at(opp, nk, &bs);
        // A name the scope checker minted (an even `NameId`, `nextFresh'
        // = succ . succ` from 0) was written in a source file, and upstream's
        // `Name` carries that binding site: a region without one is not
        // upstream's (its click target is missing).  The type checker's
        // names (odd: `♯-9`, a with-function) have none upstream either.
        //
        // Only a name of another module: this module's own names that lack
        // a site here (a with-function, minted where upstream's type checker
        // mints it) have none upstream either.
        // Nor do the names minted for printing or by the type checker's
        // own name space (`ModuleNameHash (u64::MAX - 1)`, `TC_NAME_SPACE`).
        let local = self.local_module_hash();
        let source_module = x.id.1 .0 != 0 && x.id.1 .0 < u64::MAX - 1;
        if asp.definition_site.is_none()
            && x.id.0 % 2 == 0
            && source_module
            && local.is_some_and(|h| h != x.id.1)
        {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("unknown definition site: {} ({:?}, printed {})", x.concrete, x.id, cq);
            }
            return unknown_def_site(asp);
        }
        asp
    }

    /// The binding site of a primitive sort name read back from an
    /// interface (which keeps none, see [`AbsToCon::def_name_aspects`]).
    ///
    /// `reifySort` prints `Univ u l` with `nameOfUniv` of the `SortKit`, the
    /// very `QName` its `BUILTIN` pragma bound, so upstream's binding site is
    /// that pragma's (`Agda.Primitive`'s `{-# BUILTIN TYPE Set #-}`) however
    /// the name is spelled in scope (`open Agda.Primitive renaming (Set to
    /// Type)`, which [`AbsToCon::def_name_aspects`] cannot see through).  The
    /// defining module's own scope holds that copy.
    fn sort_name_site(&self, q: &AQName) -> Option<Range> {
        if !q.name.binding_site.is_none() || !self.builtins.sorts.iter().any(|s| s.name.id == q.name.id) {
            return None;
        }
        let m = self.scope.modules.get(&q.module_name)?;
        m.name_spaces.iter().find_map(|ns| {
            ns.names.values().flat_map(|xs| xs.iter()).find_map(|an| {
                let n = &an.name.name;
                (n.id == q.name.id && !n.binding_site.is_none()).then(|| n.binding_site.clone())
            })
        })
    }

    fn name_aspects_at(&self, opp: bool, nk: NameKind, r: &Range) -> Aspects {
        let Some(files) = self.def_site_files.as_deref() else {
            return Aspects::default();
        };
        let f = r.file();
        let module = f.module_name().or_else(|| {
            let p = f.path()?;
            files.iter().find(|(q, _)| *q == p).map(|(_, m)| m.clone())
        });
        let definition_site = match (module, r.start()) {
            (Some(module), Some(start)) => Some(agda_syntax::common::aspect::DefinitionSite {
                module,
                pos: start.pos,
                here: false,
                anchor: None,
            }),
            _ => None,
        };
        Aspects {
            definition_site,
            token_based: agda_syntax::common::aspect::TokenBased::NotOnlyTokenBased,
            aspect: Some(agda_syntax::common::aspect::Aspect::Name(Some(nk), opp)),
            ..Aspects::default()
        }
    }

    /// The module hash of the names this module's scope checker mints, read
    /// off a context variable or a definition of the current module that
    /// carries a binding site.  `None` when there is neither.
    fn local_module_hash(&self) -> Option<agda_syntax::common::ModuleNameHash> {
        if let Some((_, x)) = self.locals.first() {
            return Some(x.id.1);
        }
        let m = self.scope.modules.get(&self.scope.current)?;
        m.name_spaces.iter().find_map(|ns| {
            ns.names.values().flat_map(|xs| xs.iter()).find_map(|an| {
                let n = &an.name.name;
                (!n.binding_site.is_none() && an.name.module_name == self.scope.current).then_some(n.id.1)
            })
        })
    }

    /// ragda's `--rich-messages`: `q`'s kind as the signature has it
    /// (`defnToNameKind`), where upstream's `knownIdent` prints every
    /// defined name as a `Function`; `nk` otherwise.
    fn rich_kind(&self, nk: NameKind, q: &AQName) -> NameKind {
        self.builtins.state.and_then(|s| s.kind_of(q)).unwrap_or(nk)
    }

    /// `nameAspects False nk` of an `A.AmbiguousQName`: the name's own
    /// when it is unambiguous, else no definition site.
    fn amb_name_aspects(&self, nk: NameKind, x: &a::name::AmbiguousQName, cq: &CQName) -> Aspects {
        if self.def_site_files.is_none() {
            return Aspects::default();
        }
        match x.get_unambiguous() {
            Some(q) => self.def_name_aspects(false, nk, &q.name, cq),
            None => Aspects {
                token_based: agda_syntax::common::aspect::TokenBased::NotOnlyTokenBased,
                aspect: Some(agda_syntax::common::aspect::Aspect::Name(Some(nk), false)),
                ..Aspects::default()
            },
        }
    }

    /* ------------------------------------------------------------------ */
    /* Names                                                               */
    /* ------------------------------------------------------------------ */

    /// `lookupNameInScope y`: the local the concrete name currently denotes.
    fn lookup_name_in_scope(&self, y: &CName) -> Option<&AName> {
        self.locals.iter().find(|(c, _)| c == y).map(|(_, x)| x)
    }

    fn has_concrete_names(&self, x: &AName) -> Vec<CName> {
        self.concrete_names.get(&x.id).cloned().unwrap_or_default()
    }

    /// `toConcreteName`.
    pub fn to_concrete_name(&mut self, x: &AName) -> CName {
        if c::name::IsNoName::is_no_name(&x.concrete) {
            return x.concrete.clone();
        }
        for y in self.has_concrete_names(x) {
            if self.is_good_name(x, &y) {
                return y;
            }
        }
        let y = self.choose_name(x);
        pick_concrete_name(self.concrete_names, x, y.clone());
        y
    }

    /// `isGoodName x y`: no *other* taken variable has been given `y`.
    fn is_good_name(&self, x: &AName, y: &CName) -> bool {
        self.taken_var_names
            .iter()
            .all(|z| z.id == x.id || !self.has_concrete_names(z).contains(y))
    }

    /// `chooseName`.
    fn choose_name(&mut self, x: &AName) -> CName {
        if let Some(x2) = self.lookup_name_in_scope(&x.concrete) {
            if x2.id == x.id {
                return x.concrete.clone();
            }
        }
        let taken: FxHashSet<String> = self
            .taken_var_names
            .iter()
            .flat_map(|z| self.has_concrete_names(z))
            .map(|n| n.to_raw_name())
            .collect();
        // See [`take_unpicked_clash`]: another taken variable spelled like
        // `x` whose name has not been picked yet.
        let raw = x.concrete.to_raw_name();
        for z in self.taken_var_names.iter().filter(|_| BINDING.with(|b| b.get())) {
            if z.id != x.id && z.concrete.to_raw_name() == raw && self.has_concrete_names(z).is_empty() {
                UNPICKED_CLASH.with(|c| c.borrow_mut().push(z.id));
            }
        }
        let mode = if self.unicode {
            c::name::FreshNameMode::UnicodeSubscript
        } else {
            c::name::FreshNameMode::AsciiCounter
        };
        let defs = &self.taken_def_names;
        c::name::first_non_taken_name(
            mode,
            |n| match n {
                CName::NoName { .. } => false,
                CName::Name { .. } => defs.contains(&parts_key(n)) || taken.contains(&n.to_raw_name()),
            },
            x.concrete.clone(),
        )
    }

    /// `toConcreteName x` for a binder the printed term introduces, the only
    /// case [`take_unpicked_clash`] records: a context variable's own name
    /// is not affected by what is printed inside it.
    fn to_concrete_binder_name(&mut self, x: &AName) -> CName {
        BINDING.with(|b| b.set(true));
        let y = self.to_concrete_name(x);
        BINDING.with(|b| b.set(false));
        y
    }

    /// `bindName x ret`: run `k` with `x` bound to its chosen concrete name.
    fn bind_name<R>(&mut self, x: &AName, k: impl FnOnce(&mut Self, CName) -> TCM<R>) -> TCM<R> {
        let y = self.to_concrete_binder_name(x);
        // `local (addBinding y x)`.
        self.taken_var_names.push(x.clone());
        self.locals.insert(0, (y.clone(), x.clone()));
        let r = k(self, y);
        self.locals.remove(0);
        self.taken_var_names.pop();
        r
    }

    /// `lookupQName ambCon x`.
    pub fn lookup_qname(&mut self, amb: AllowAmbiguousNames, x: &AQName) -> TCM<CQName> {
        if self.ext_lam_heads.contains(&x.name.id) {
            return Ok(CQName::QName(x.name.concrete.clone()));
        }
        let ys = self.scope.inverse_scope_lookup_name_(amb, x);
        for qy in ys {
            match &qy {
                CQName::Qual(..) => return Ok(qy),
                CQName::QName(y) => match self.lookup_name_in_scope(y) {
                    Some(x2) if x2.id != x.name.id => continue,
                    _ => return Ok(qy),
                },
            }
        }
        // "Found no concrete name".  Upstream prints the name as it stands
        // (`lookupQName`, `AbstractToConcrete.hs`), which for a name the
        // checkers generated (`.extendedlambda3`, `with-12`, an anonymous
        // module's `_`) shows a number or a spelling this port does not
        // reproduce: refuse rather than print a different name.  An
        // anonymous module (`module _ … where`) is the exception: it prints
        // as nothing at all (`instance Pretty QName`: "don't print anonymous
        // modules", `isUnderscore m`), so `Cubical.Foo._.bar` is shown as
        // `Cubical.Foo.bar` whatever its number.  So is a with-function's
        // name (`withFunctionName`: `with-N`, `-rewriteN`, `-invertN`, `N` a
        // `NameId`'s number) whose number is known to be upstream's.
        if x.module_name.to_list().iter().any(|n| !n.concrete.is_underscore() && is_generated_name(&n.concrete))
            || (is_generated_name(&x.name.concrete) && !is_faithful_with_function_name(&x.name))
        {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("lookup_qname: generated name not in scope: {x} ({:?})", x.name.id);
            }
            return Err(ni("printing a generated name that is not in scope"));
        }
        match x.to_concrete() {
            // "we unqualify the name if we are generating clauses for a case
            // split" (#3209).
            qy @ CQName::Qual(..) if self.unqualify_out_of_scope => {
                Ok(set_not_in_scope_q(CQName::QName(qy.unqualify().clone())))
            }
            qy @ CQName::Qual(..) => Ok(set_not_in_scope_q(qy)),
            CQName::QName(_) => {
                let y = self.choose_name(&x.name);
                Ok(CQName::QName(y))
            }
        }
    }

    /* ------------------------------------------------------------------ */
    /* Recovering pattern synonyms                                         */
    /* ------------------------------------------------------------------ */

    /// `getAllPatternSyns`, as `recoverPatternSyn` (`AbstractToConcrete.hs:
    /// 1917-1940`) filters and orders it: `reverse $ Map.toList psyns`, only
    /// the synonyms with a constructor right-hand side (#2828), each with its
    /// `score` (the constructors its pattern folds).
    pub fn set_pattern_syns(&mut self, defs: &a::PatternSynDefns) {
        let mut v = Vec::new();
        for (q, d) in defs.iter().rev() {
            if !matches!(d.pattern, a::Pattern::ConP(_)) {
                continue;
            }
            let mut score = 0usize;
            agda_syntax::abstract_syntax::pattern::APatternLike::fold_a_pattern(&d.pattern, &mut |p| {
                if matches!(p, a::Pattern::ConP(_)) {
                    score += 1;
                }
            });
            v.push((q.clone(), d.clone(), score));
        }
        self.pattern_syns = std::rc::Rc::new(v);
    }

    /// `recoverPatternSyn`'s choice among the matching synonyms: those whose
    /// shortest concrete name in scope is unqualified (#3879), the highest
    /// `score` first, ties in list order (`sortBy` is stable).
    fn choose_pattern_syn<T>(
        &self,
        mut matches: impl FnMut(&a::PatternSynDefn) -> Option<T>,
    ) -> Option<(AQName, T)> {
        if !self.fold_pattern_synonyms {
            return None;
        }
        let syns = self.pattern_syns.clone();
        let mut best: Option<(AQName, T, usize)> = None;
        for (q, d, score) in syns.iter() {
            if best.as_ref().is_some_and(|(_, _, s)| *s >= *score) {
                continue;
            }
            let Some(args) = matches(d) else { continue };
            // `C.QName{} <- toList $ listToMaybe $ inverseScopeLookupName q scope`.
            if !matches!(self.scope.inverse_scope_lookup_name(q).first(), Some(CQName::QName(_))) {
                continue;
            }
            best = Some((q.clone(), args, *score));
        }
        best.map(|(q, args, _)| (q, args))
    }

    /// `tryToRecoverPatternSyn e fallback`'s recovery: `Some` when a synonym
    /// folds `e`, printed as the synonym applied to the matched arguments
    /// (`A.unAppView $ Application (A.PatternSyn $ unambiguous c) args`, the
    /// arguments `setHiding h $ defaultNamedArg arg`).
    fn try_recover_pattern_syn(&mut self, e: &a::Expr) -> TCM<Option<c::Expr>> {
        let Some((q, args)) =
            self.choose_pattern_syn(|d| agda_syntax::abstract_syntax::pattern_synonyms::match_pattern_syn(d, e.clone()))
        else {
            return Ok(None);
        };
        let head = a::Expr::PatternSyn(Box::new(agda_syntax::abstract_syntax::name::AmbiguousQName::unambiguous(q)));
        let e2 = head.app(args.into_iter().map(|wh| {
            let mut na = agda_syntax::common::default_named_arg(wh.thing);
            na.info.hiding = wh.hiding;
            na
        }));
        Ok(Some(self.expr(&e2)?))
    }

    /// `tryToRecoverPatternSynP p fallback`'s recovery
    /// (`AbstractToConcrete.hs:1906-1908`): `PatternSynP patNoRange
    /// (unambiguous c) args`.
    fn try_recover_pattern_syn_p(&mut self, p: &a::Pattern) -> TCM<Option<c::Pattern>> {
        let Some((q, args)) = self
            .choose_pattern_syn(|d| agda_syntax::abstract_syntax::pattern_synonyms::match_pattern_syn_p(d, p.clone()))
        else {
            return Ok(None);
        };
        let args: Vec<NamedArg<a::Pattern>> = args
            .into_iter()
            .map(|wh| {
                let mut na = agda_syntax::common::default_named_arg(wh.thing);
                na.info.hiding = wh.hiding;
                na
            })
            .collect();
        let p2 = a::Pattern::PatternSynP(Box::new(a::pat::PatternSynP {
            info: agda_syntax::info::PatInfo(Range::None),
            name: agda_syntax::abstract_syntax::name::AmbiguousQName::unambiguous(q),
            args: args.into(),
        }));
        Ok(Some(self.pattern(&p2)?))
    }

    /* ------------------------------------------------------------------ */
    /* Precedence                                                          */
    /* ------------------------------------------------------------------ */

    fn with_prec<R>(&mut self, p: Precedence, k: impl FnOnce(&mut Self) -> TCM<R>) -> TCM<R> {
        let saved = self.prec.clone();
        self.prec.push(p);
        let r = k(self);
        self.prec = saved;
        r
    }

    /// `toConcreteCtx p`.
    pub fn expr_ctx(&mut self, p: Precedence, e: &a::Expr) -> TCM<c::Expr> {
        self.with_prec(p, |me| me.expr(e))
    }

    /// `toConcreteTop`.
    pub fn expr_top(&mut self, e: &a::Expr) -> TCM<c::Expr> {
        self.expr_ctx(Precedence::TopCtx, e)
    }

    /// `toConcreteHiding h`.
    fn expr_hiding(&mut self, h: Hiding, e: &a::Expr) -> TCM<c::Expr> {
        match h {
            Hiding::NotHidden => self.expr(e),
            _ => self.expr_top(e),
        }
    }

    /// `bracket par m`.
    fn bracket(&self, par: impl FnOnce(&PrecedenceStack) -> bool, e: c::Expr) -> c::Expr {
        if par(&self.prec) {
            let r = e.range();
            c::Expr::Paren(r, Box::new(e))
        } else {
            e
        }
    }

    /// `withContextPrecedence (ArgumentCtx PreferParen) $
    /// abstractToConcreteHiding a a`: a named argument at argument
    /// precedence (`Pretty/Call.hs`' `hPretty`).
    pub fn named_arg_in_argument_ctx(&mut self, a: &NamedArg<a::Expr>) -> TCM<NamedArg<c::Expr>> {
        self.with_prec(Precedence::ArgumentCtx(agda_syntax::fixity::ParenPreference::PreferParen), |me| {
            me.named_arg(a)
        })
    }

    /// `toConcrete (Arg i a) = Arg i <$> toConcreteHiding i a`, for a named
    /// argument.
    fn named_arg(&mut self, a: &NamedArg<a::Expr>) -> TCM<NamedArg<c::Expr>> {
        let e = self.expr_hiding(a.info.hiding, &a.thing.thing)?;
        Ok(Arg::new(a.info.clone(), Named::new(a.thing.name.clone(), e)))
    }

    /* ------------------------------------------------------------------ */
    /* Expressions                                                         */
    /* ------------------------------------------------------------------ */

    /// `instance ToConcrete A.Expr`.
    pub fn expr(&mut self, e: &a::Expr) -> TCM<c::Expr> {
        self.depth += 1;
        let r = if self.depth > MAX_DEPTH {
            Err(ni("printing an expression nested deeper than the printer's bound"))
        } else {
            self.expr_(e)
        };
        self.depth -= 1;
        r
    }

    fn expr_(&mut self, e: &a::Expr) -> TCM<c::Expr> {
        match e {
            a::Expr::Var(x) => {
                let y = self.to_concrete_name(x);
                let asp = self.name_aspects(false, NameKind::Bound, x);
                Ok(known_ident_(asp, CQName::QName(y)))
            }
            a::Expr::Def_(d) => {
                let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, &d.name)?;
                let nk = self.rich_kind(NameKind::Function, &d.name);
                let asp = match self.sort_name_site(&d.name) {
                    Some(bs) => self.name_aspects_at(false, nk, &bs),
                    None => self.def_name_aspects(false, nk, &d.name.name, &q),
                };
                let q = match d.suffix {
                    a::Suffix::NoSuffix => q,
                    a::Suffix::Suffix(i) => add_suffix_concrete(self.unicode, i as u64, q),
                };
                Ok(known_ident_(asp, q))
            }
            a::Expr::Proj(p) => {
                let q = self.lookup_qname(
                    AllowAmbiguousNames::AmbiguousConProjs,
                    p.name.head_amb_q(),
                )?;
                let asp = self.amb_name_aspects(NameKind::Field, &p.name, &q);
                if p.origin == agda_syntax::common::ProjOrigin::ProjPrefix {
                    Ok(known_ident_(asp, q))
                } else {
                    Ok(c::Expr::Dot(Default::default(), Box::new(known_ident_(asp, q))))
                }
            }
            a::Expr::Con(cs) => {
                // `tryToRecoverPatternSyn e $ knownIdent … <$> toConcrete (headAmbQ c)`
                // (`AbstractToConcrete.hs:838`).
                if let Some(r) = self.try_recover_pattern_syn(e)? {
                    return Ok(r);
                }
                let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, cs.head_amb_q())?;
                let nk = self.rich_kind(NameKind::Constructor(AspInduction::Inductive), cs.head_amb_q());
                let asp = self.amb_name_aspects(nk, cs, &q);
                Ok(known_ident_(asp, q))
            }
            a::Expr::Lit(l) => {
                // `tryToRecoverPatternSyn e $ …` (`AbstractToConcrete.hs:844-849`).
                if let Some(r) = self.try_recover_pattern_syn(e)? {
                    return Ok(r);
                }
                match &l.literal {
                    // `x <- lookupQName AmbiguousNothing x; bracket appBrackets $
                    // return $ C.App r (C.Quote r) (defaultNamedArg $ C.Ident x)`
                    // (`AbstractToConcrete.hs:844-848`).
                    Literal::LitQName(x) => {
                        let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousNothing, x)?;
                        let r = l.info.0.clone();
                        let e = c::Expr::App(
                            r.clone(),
                            Box::new(c::App {
                                fun: c::Expr::Quote(r),
                                arg: agda_syntax::common::default_named_arg(c::Expr::Ident(Box::new(q))),
                            }),
                        );
                        Ok(self.bracket(fx::app_brackets, e))
                    }
                    lit => Ok(c::Expr::Lit(l.info.0.clone(), Box::new(lit.clone()))),
                }
            }
            // "We print question marks with their interaction id, in case
            // @metaNumber /= Nothing@ ... or @preserveIIds == True@."
            a::Expr::QuestionMark(q) => {
                // A source `?` (no number to print) is `?` whatever its id.
                if self.refuse_metas && (self.preserve_iids || q.info.number.is_some()) {
                    return Err(ni("printing a metavariable in an error message"));
                }
                let n = (self.preserve_iids || q.info.number.is_some()).then_some(q.id.0);
                Ok(c::Expr::QuestionMark(q.info.range.clone(), n))
            }
            a::Expr::Underscore(mi) => {
                if self.refuse_metas && mi.number.is_some() {
                    return Err(ni("printing a metavariable in an error message"));
                }
                let name = mi
                    .number
                    .map(|m| named_meta(mi.suggestion, m.id.saturating_sub(self.meta_base)));
                Ok(c::Expr::Underscore(mi.range.clone(), name.map(|s| agda_utils::intern(&s))))
            }
            a::Expr::Dot(d) => {
                let e = self.expr(&d.expr)?;
                Ok(c::Expr::Dot(Default::default(), Box::new(e)))
            }
            a::Expr::App(ap) => self.app(e, ap),
            a::Expr::Lam(_) => self.lam(e),
            a::Expr::AbsurdLam(al) => {
                let r = c::Expr::AbsurdLam(al.info.0.clone(), al.hiding);
                Ok(self.bracket(fx::lam_brackets, r))
            }
            a::Expr::Pi(_) => self.pi(e),
            a::Expr::Fun(f) => {
                // `ctx = if isRelevant a then FunctionSpaceDomainCtx else
                // DotPatternCtx`.
                let rel = agda_syntax::common::is_relevant(&f.domain.info);
                let ctx = if rel {
                    Precedence::FunctionSpaceDomainCtx
                } else {
                    Precedence::DotPatternCtx
                };
                let a_e = self.with_prec(ctx, |me| me.expr_hiding(f.domain.info.hiding, &f.domain.thing))?;
                let b_e = self.expr_top(&f.codomain)?;
                // `mkArg`: a hidden/instance domain becomes `{A}`/`{{A}}`.
                let a_e = match f.domain.info.hiding {
                    Hiding::Hidden => c::Expr::HiddenArg(a_e.range(), Box::new(Named::new(None, a_e))),
                    Hiding::Instance(_) => {
                        c::Expr::InstanceArg(a_e.range(), Box::new(Named::new(None, a_e)))
                    }
                    Hiding::NotHidden => a_e,
                };
                // `addRel`.
                let a_e = match &f.domain.info.modality.relevance {
                    agda_syntax::common::Relevance::Irrelevant(_) => {
                        c::Expr::Dot(Default::default(), Box::new(a_e))
                    }
                    agda_syntax::common::Relevance::ShapeIrrelevant(_) => {
                        c::Expr::DoubleDot(Default::default(), Box::new(a_e))
                    }
                    agda_syntax::common::Relevance::Relevant(_) => a_e,
                };
                // `setRelevance relevant $ setModality (getModality a') $
                // defaultArg …`: the modality is kept, the relevance printed
                // as the dot instead.
                let mut info = agda_syntax::common::default_arg_info();
                info.modality = f.domain.info.modality.clone();
                info.modality.relevance = agda_syntax::common::relevant();
                let r = c::Expr::Fun(
                    Range::None,
                    Box::new(c::Fun {
                        domain: Arg::new(info, a_e),
                        codomain: b_e,
                    }),
                );
                Ok(self.bracket(fx::pi_brackets, r))
            }
            a::Expr::ScopedExpr(s) => self.expr(&s.expr),
            a::Expr::Qualified(q) => self.expr(&q.expr),
            // "print irrelevant things as ordinary things": `.(e)`.
            a::Expr::DontCare(e) => {
                let ce = self.expr(e)?;
                let r = ce.range();
                Ok(c::Expr::Dot(
                    Default::default(),
                    Box::new(c::Expr::Paren(r, Box::new(ce))),
                ))
            }
            a::Expr::Highlighted(h) => self.expr(&h.expr),
            // `toConcrete (A.PatternSyn n) = knownIdent (Asp.Constructor
            // Inductive) n <$> toConcrete (headAmbQ n)` (`AbstractToConcrete.hs:835`).
            a::Expr::PatternSyn(n) => {
                let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, n.head_amb_q())?;
                let asp = self.amb_name_aspects(NameKind::Constructor(AspInduction::Inductive), n, &q);
                Ok(known_ident_(asp, q))
            }
            a::Expr::Macro(_) => Err(ni("printing a macro name")),
            // ```haskell
            // toConcrete (A.WithApp i e es) =
            //   bracket withAppBrackets $ do
            //     e <- toConcreteCtx WithFunCtx e
            //     es <- mapM (toConcreteCtx WithArgCtx) es
            //     return $ C.WithApp (getRange i) e es
            // ```
            a::Expr::WithApp(w) => {
                let head = self.expr_ctx(Precedence::WithFunCtx, &w.fun)?;
                let mut alts = Vec::with_capacity(w.args.len());
                for e in w.args.iter() {
                    alts.push(self.expr_ctx(Precedence::WithArgCtx, e)?);
                }
                let alternatives = agda_utils::list1::List1::from_vec(alts).expect("List1 maps to List1");
                let r = c::Expr::WithApp(
                    agda_syntax::position::HasRange::range(&w.info),
                    Box::new(c::WithApp { head, alternatives }),
                );
                Ok(self.bracket(fx::with_app_brackets, r))
            }
            a::Expr::ExtendedLam(el) => self.ext_lam(el),
            a::Expr::Generalized(_) => Err(ni("printing a generalized expression")),
            a::Expr::Let(_) => Err(ni("printing a let")),
            // `toConcrete (A.Rec kwr i fs) = bracket appBrackets $ C.Rec kwr
            // (getRange i) . map (fmap (\x -> ModuleAssignment x [] …)) <$>
            // toConcreteTop fs` (`AbstractToConcrete.hs:1009`).  Field
            // assignments only.
            a::Expr::Rec(r) => {
                let mut fs = Vec::with_capacity(r.assigns.len());
                for ra in r.assigns.iter() {
                    match ra {
                        a::RecordAssign::Field(fa) => {
                            let e = self.expr_top(&fa.expr)?;
                            fs.push(c::RecordAssignment::FieldAssignment(c::FieldAssignment {
                                name: fa.name.clone(),
                                expr: e,
                            }));
                        }
                        a::RecordAssign::Module(..) => return Err(ni("printing a record expression with a module part")),
                    }
                }
                let e = c::Expr::Rec(
                    Default::default(),
                    Box::new(c::Rec { range: r.info.0.clone(), assignments: fs.into_boxed_slice() }),
                );
                Ok(self.bracket(fx::app_brackets, e))
            }
            // `toConcrete (A.RecUpdate kwr i e fs) = bracket appBrackets $
            // C.RecUpdate kwr (getRange i) <$> toConcrete e <*> toConcreteTop
            // fs` (`AbstractToConcrete.hs:1013`).
            a::Expr::RecUpdate(u) => {
                let e0 = self.expr(&u.expr)?;
                let mut fs = Vec::with_capacity(u.assigns.len());
                for fa in u.assigns.iter() {
                    let e = self.expr_top(&fa.expr)?;
                    fs.push(c::FieldAssignment { name: fa.name.clone(), expr: e });
                }
                let e = c::Expr::RecUpdate(
                    Default::default(),
                    Box::new(c::RecUpdate {
                        range: u.info.0.clone(),
                        expr: e0,
                        fields: fs.into_boxed_slice(),
                    }),
                );
                Ok(self.bracket(fx::app_brackets, e))
            }
            a::Expr::RecWhere(_)
            | a::Expr::RecUpdateWhere(_) => Err(ni("printing a record expression")),
            a::Expr::Quote(_) | a::Expr::QuoteTerm(_) | a::Expr::Unquote(_) => {
                Err(ni("printing a reflection keyword"))
            }
        }
    }

    /// `toConcrete (A.ExtendedLam i di erased qname cs)`
    /// (`AbstractToConcrete.hs:930-967`): the clauses, printed as
    /// declarations of `qname`, with the `qname` head removed from each
    /// left-hand side again (`removeApp`), under `lamBrackets`.
    ///
    /// `--hidden-argument-puns`' `noPun` has nothing left to do: the
    /// arguments went through `applyTo`'s `avoidPun` already.
    fn ext_lam(&mut self, el: &a::expr::ExtendedLam) -> TCM<c::Expr> {
        // `decls <- sconcat <$> toConcrete cs`: each clause binds its own
        // pattern variables (`bindToConcrete lhs`), which end with it.
        self.ext_lam_heads.push(el.name.name.id);
        let taken = self.taken_var_names.clone();
        let locals = self.locals.clone();
        let mut decls = Vec::new();
        let mut res = Ok(());
        for cl in el.clauses.iter() {
            match self.core_clause(cl) {
                Ok(ds) => decls.extend(ds),
                Err(e) => {
                    res = Err(e);
                    break;
                }
            }
            self.taken_var_names = taken.clone();
            self.locals = locals.clone();
        }
        self.taken_var_names = taken;
        self.locals = locals;
        self.ext_lam_heads.pop();
        res?;
        // `namedPat np`: a hidden or instance argument keeps its braces.
        fn named_pat(np: NamedArg<c::Pattern>) -> c::Pattern {
            match np.info.hiding {
                Hiding::NotHidden => np.thing.thing,
                Hiding::Hidden => c::Pattern::HiddenP(Range::None, Box::new(np.thing)),
                Hiding::Instance(_) => c::Pattern::InstanceP(Range::None, Box::new(np.thing)),
            }
        }
        // `removeApp`, iteratively: the spine of `AppP`s down to the head.
        fn remove_app(p: c::Pattern) -> Vec<c::Pattern> {
            let mut args: Vec<c::Pattern> = Vec::new();
            let mut cur = p;
            loop {
                match cur {
                    c::Pattern::RawAppP(_, ps) => {
                        let mut v: Vec<c::Pattern> = ps.into_vec();
                        v.remove(0);
                        v.extend(args.into_iter().rev());
                        return v;
                    }
                    c::Pattern::AppP(ap) => {
                        let ap = *ap;
                        let is_head = matches!(ap.fun, c::Pattern::IdentP(..));
                        args.push(named_pat(ap.arg));
                        if is_head {
                            args.reverse();
                            return args;
                        }
                        cur = ap.fun;
                    }
                    // #3136: the unapplied `.extendedlambda` identifier.
                    c::Pattern::IdentP(..) => {
                        args.reverse();
                        return args;
                    }
                    // "this is actually not impossible": `return [p]`.
                    other => {
                        let mut v = vec![other];
                        v.extend(args.into_iter().rev());
                        return v;
                    }
                }
            }
        }
        let mut clauses = Vec::with_capacity(decls.len());
        for d in decls {
            match d {
                c::Declaration::FunClause(fc)
                    if fc.lhs.rewrite_eqn.is_empty()
                        && fc.lhs.with_expr.is_empty()
                        && matches!(fc.where_clause, c::WhereClause::NoWhere) =>
                {
                    let fc = *fc;
                    clauses.push(c::LamClause {
                        lhs: remove_app(fc.lhs.original_pattern).into_boxed_slice(),
                        rhs: fc.rhs,
                        catchall: fc.catchall,
                    });
                }
                _ => return Err(ni("an extended lambda clause that is not a plain clause (__IMPOSSIBLE__)")),
            }
        }
        let Some(clauses) = List1::from_vec(clauses) else {
            return Err(ni("an extended lambda with no clauses (__IMPOSSIBLE__)"));
        };
        let e = c::Expr::ExtendedLam(
            el.info.0.clone(),
            Box::new(c::ExtendedLam { erased: el.erased.clone(), clauses }),
        );
        Ok(self.bracket(fx::lam_brackets, e))
    }

    /// The `A.App` case.
    fn app(&mut self, e: &a::Expr, ap: &a::expr::App) -> TCM<c::Expr> {
        // Overloaded literals inserted by the system.
        // `getHead e1` and the `A.Lit{}` match look through no `ScopedExpr`:
        // the inserted `fromNat` application is built unscoped by the scope
        // checker, while a user-written head or argument is scope-annotated.
        let head = get_head_unscoped(&ap.fun);
        if let (Some(Hd::Def(q)), a::Expr::Lit(l)) = (&head, &ap.arg.thing.thing) {
            let visible = ap.arg.info.hiding == Hiding::NotHidden;
            let inserted = ap.info.origin == Origin::Inserted;
            if visible && inserted {
                let is = |b: &Option<AQName>| b.as_ref().is_some_and(|b| b.name.id == q.name.id);
                if is(&self.builtins.from_nat) || is(&self.builtins.from_string) {
                    return self.expr(&ap.arg.thing.thing);
                }
                if is(&self.builtins.from_neg) {
                    if let Literal::LitNat(n) = &l.literal {
                        let neg = a::Expr::Lit(Box::new(a::expr::Lit {
                            info: l.info.clone(),
                            literal: Literal::LitNat(-n.clone()),
                        }));
                        return self.expr(&neg);
                    }
                }
            }
        }
        // `tryToRecoverPatternSyn e` (`AbstractToConcrete.hs:1887-1903`):
        // not for a user-written application, and only when the head is a
        // constructor or a literal (`litOrCon`).
        if !self.pattern_syns.is_empty() && ap.info.origin != Origin::UserWritten {
            let v = a::views::app_view(e.clone());
            if matches!(strip(&v.head), a::Expr::Con(_) | a::Expr::Lit(_)) {
                if let Some(r) = self.try_recover_pattern_syn(e)? {
                    return Ok(r);
                }
            }
        }
        if let Some(r) = self.try_recover_op_app(e)? {
            return Ok(r);
        }
        if let Some(n) = self.recover_natural(e) {
            return Ok(c::Expr::Lit(Range::None, Box::new(Literal::LitNat(n.into()))));
        }
        // The fallback application.
        let lam_arg = is_lambda(&ap.arg);
        let pp = fx::prefer_parenless(ap.info.parens) && lam_arg;
        let e1 = self.expr_ctx(Precedence::FunctionCtx, &ap.fun)?;
        let e2 = self.with_prec(Precedence::ArgumentCtx(ap.info.parens), |me| me.named_arg(&ap.arg))?;
        let r = c::Expr::App(
            ap.info.range.clone(),
            Box::new(c::App {
                fun: e1,
                arg: hidden_arg_wrap(e2),
            }),
        );
        Ok(self.bracket(|ps| fx::app_brackets_lam(pp, ps), r))
    }

    /// `recoverNatural`. Like upstream's `explore`, this does not look through
    /// `ScopedExpr`: the scope checker wraps every user-written subexpression
    /// (`annotateExpr`), so a user-written `suc 2` is not folded to `3`; only
    /// unscoped (reified) `suc`/`zero`/literal chains are.
    fn recover_natural(&self, e: &a::Expr) -> Option<num_bigint::BigInt> {
        let zero = self.builtins.zero.as_ref()?;
        let suc = self.builtins.suc.as_ref()?;
        let mut k = num_bigint::BigInt::from(0u32);
        let mut cur = e;
        loop {
            match cur {
                a::Expr::App(ap) => match &ap.fun {
                    a::Expr::Con(cq)
                        if cq.get_unambiguous().is_some_and(|f| f.name.id == suc.name.id) =>
                    {
                        k += 1u32;
                        cur = &ap.arg.thing.thing;
                    }
                    _ => return None,
                },
                a::Expr::Con(cq) if cq.get_unambiguous().is_some_and(|x| x.name.id == zero.name.id) => {
                    return Some(k)
                }
                a::Expr::Lit(l) => match &l.literal {
                    Literal::LitNat(n) => return Some(k + n),
                    _ => return None,
                },
                _ => return None,
            }
        }
    }

    /// `tryToRecoverOpApp` / `recoverOpApp`, for expressions.
    fn try_recover_op_app(&mut self, e: &a::Expr) -> TCM<Option<c::Expr>> {
        // `view e`: a series of inserted lambdas is a section, provided the
        // lambda-bound variables appear, in order, as top-level arguments and
        // nowhere else (`sectionArgs`); `None` marks a section's hole.
        let lv = a::views::lam_view(e.clone());
        let inserted: Option<Vec<a::name::NameId>> = if lv.bindings.is_empty() {
            None
        } else {
            lv.bindings
                .iter()
                .map(|b| match b {
                    a::LamBinding::DomainFree(df)
                        if df.binder.info.origin == Origin::Inserted
                            && df.binder.info.hiding == Hiding::NotHidden =>
                    {
                        Some(df.binder.thing.thing.name.0.id)
                    }
                    _ => None,
                })
                .collect()
        };
        type SArg = Option<(agda_syntax::info::AppInfo, a::Expr)>;
        let (head, args): (a::Expr, Vec<NamedArg<SArg>>) = match inserted {
            Some(xs) => {
                let v = a::views::app_view_(lv.body.clone());
                let mut out: Vec<NamedArg<SArg>> = Vec::with_capacity(v.args.len());
                let mut k = 0usize;
                for arg in v.args {
                    let visible = arg.info.hiding == Hiding::NotHidden;
                    let is_next = match strip(&arg.thing.thing.1) {
                        a::Expr::Var(y) => k < xs.len() && y.id == xs[k],
                        _ => false,
                    };
                    if visible && is_next {
                        k += 1;
                        out.push(Arg::new(arg.info, Named::new(arg.thing.name, None)));
                        continue;
                    }
                    let mut mentions = false;
                    agda_syntax::abstract_syntax::views::ExprLike::fold_expr(
                        &arg.thing.thing.1,
                        &mut |s: &a::Expr| {
                            if let a::Expr::Var(y) = s {
                                if xs.contains(&y.id) {
                                    mentions = true;
                                }
                            }
                        },
                    );
                    if visible && !mentions {
                        out.push(Arg::new(arg.info, Named::new(arg.thing.name, Some(arg.thing.thing))));
                    } else {
                        return Ok(None);
                    }
                }
                if k != xs.len() {
                    return Ok(None);
                }
                (v.head, out)
            }
            None => {
                let v = a::views::app_view_(e.clone());
                let args = v
                    .args
                    .into_iter()
                    .map(|a| Arg::new(a.info, Named::new(a.thing.name, Some(a.thing.thing))))
                    .collect();
                (v.head, args)
            }
        };
        let Some(hd) = get_head(&head) else {
            return Ok(None);
        };
        if !args.iter().all(|a| a.info.hiding == Hiding::NotHidden) {
            return Ok(None);
        }
        let args: Vec<SArg> = args.into_iter().map(|a| a.thing.thing).collect();
        let (x, n): (CQName, AName) = match &hd {
            Hd::Var(n) => {
                if c::name::IsNoName::is_no_name(&n.concrete) {
                    return Ok(None);
                }
                (CQName::QName(self.to_concrete_name(n)), n.clone())
            }
            Hd::Def(q) => {
                if q.name.concrete.to_string().starts_with(".extendedlambda") {
                    return Ok(None);
                }
                (
                    self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, q)?,
                    q.name.clone(),
                )
            }
            Hd::Con(q) => (
                self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, q)?,
                q.name.clone(),
            ),
        };
        if args.is_empty() {
            return Ok(None);
        }
        // `resolveName_ x n'`: the fixity of the name the chosen spelling
        // resolves to, among the candidates `{n'}`.
        let (fixity, nk) = self.resolve_fixity_kind(&x, &n);
        let nk = match &hd {
            Hd::Def(q) | Hd::Con(q) => self.rich_kind(nk, q),
            Hd::Var(_) => nk,
        };
        let op_asp =self.def_name_aspects(true, nk, &n, &x);
        let xs = x.unqualify();
        let parts = xs.name_parts();
        let holes = parts.iter().filter(|p| p.is_hole()).count();
        if args.len() != holes {
            return Ok(None);
        }
        let first_hole = parts.head().is_hole();
        let last_hole = parts.last().is_hole();
        // `skipParens`: a section's hole never skips them.
        let skip_parens = |a: &SArg| match a {
            None => false,
            Some((i, e)) => is_lambda_expr(e) && fx::prefer_parenless(i.parens),
        };
        let n_args = args.len();
        let mut es: Vec<Option<c::Expr>> = Vec::with_capacity(n_args);
        let conv = |me: &mut Self, p: Precedence, a: &SArg| -> TCM<Option<c::Expr>> {
            match a {
                None => Ok(None),
                Some((_, e)) => Ok(Some(me.expr_ctx(p, e)?)),
            }
        };
        let rparen = |a: &SArg| match a {
            None => fx::ParenPreference::PreferParen,
            Some((i, _)) => i.parens,
        };
        let r = if first_hole && last_hole {
            // binary
            if n_args < 2 {
                return Ok(None);
            }
            let an = &args[n_args - 1];
            let skip = skip_parens(an);
            es.push(conv(self, Precedence::LeftOperandCtx(fixity.clone()), &args[0])?);
            for a in &args[1..n_args - 1] {
                es.push(conv(self, Precedence::InsideOperandCtx, a)?);
            }
            es.push(conv(self, Precedence::RightOperandCtx(fixity.clone(), rparen(an)), an)?);
            let r = c_op_app(op_asp.clone(), &x, &n, es);
            self.bracket(|ps| fx::op_brackets_lam(skip, &fixity, ps), r)
        } else if last_hole {
            // prefix
            let an = &args[n_args - 1];
            let skip = skip_parens(an);
            for a in &args[..n_args - 1] {
                es.push(conv(self, Precedence::InsideOperandCtx, a)?);
            }
            es.push(conv(self, Precedence::RightOperandCtx(fixity.clone(), rparen(an)), an)?);
            let r = c_op_app(op_asp.clone(), &x, &n, es);
            self.bracket(|ps| fx::op_brackets_lam(skip, &fixity, ps), r)
        } else if first_hole {
            // postfix
            es.push(conv(self, Precedence::LeftOperandCtx(fixity.clone()), &args[0])?);
            for a in &args[1..] {
                es.push(conv(self, Precedence::InsideOperandCtx, a)?);
            }
            let r = c_op_app(op_asp.clone(), &x, &n, es);
            self.bracket(|ps| fx::op_brackets(&fixity, ps), r)
        } else {
            // roundfix
            for a in &args {
                es.push(conv(self, Precedence::InsideOperandCtx, a)?);
            }
            let r = c_op_app(op_asp.clone(), &x, &n, es);
            self.bracket(fx::round_fix_brackets, r)
        };
        Ok(Some(r))
    }

    /// `resolveName_ x n'`'s fixity and name kind (`recoverOpApp`'s
    /// `doQNameHelper`, `AbstractToConcrete.hs:1828`): `VarName -> Bound`,
    /// `DefinedName -> Function`, `FieldName -> Field`, `ConstructorName`
    /// and `PatternSynResName -> Constructor Inductive`, `UnknownName ->
    /// (noFixity, Bound)`.
    fn resolve_fixity_kind(&self, x: &CQName, n: &AName) -> (Fixity, NameKind) {
        use agda_syntax::abstract_syntax::name::KindOfName as K;
        if let CQName::QName(y) = x {
            if let Some(v) = self.lookup_name_in_scope(y) {
                return (v.fixity.fixity.clone(), NameKind::Bound);
            }
        }
        let found: Vec<agda_syntax::abstract_syntax::name::AbstractName> = self.scope.scope_lookup(x);
        match found.iter().find(|a| a.name.name.id == n.id) {
            Some(a) => (
                a.name.name.fixity.fixity.clone(),
                match a.kind {
                    K::ConName | K::CoConName | K::PatternSynName => {
                        NameKind::Constructor(AspInduction::Inductive)
                    }
                    K::FldName => NameKind::Field,
                    _ => NameKind::Function,
                },
            ),
            None => (Fixity::NONE, NameKind::Bound),
        }
    }

    /// The fixity half of `resolveName_ x n'`.
    fn resolve_fixity(&self, x: &CQName, n: &AName) -> Fixity {
        if let CQName::QName(y) = x {
            if let Some(v) = self.lookup_name_in_scope(y) {
                return v.fixity.fixity.clone();
            }
        }
        let found: Vec<agda_syntax::abstract_syntax::name::AbstractName> = self.scope.scope_lookup(x);
        match found.iter().find(|a| a.name.name.id == n.id) {
            Some(a) => a.name.name.fixity.fixity.clone(),
            None if found.is_empty() => Fixity::NONE,
            // An ambiguous resolution that does not contain the candidate is
            // `UnknownName` upstream too.
            None => Fixity::NONE,
        }
    }

    /// The `A.Lam` case.
    fn lam(&mut self, e: &a::Expr) -> TCM<c::Expr> {
        if let Some(r) = self.try_recover_op_app(e)? {
            return Ok(r);
        }
        let (bs, body) = lam_view_drop_inserted(e);
        if bs.is_empty() {
            return self.expr(&body);
        }
        self.bind_lam_bindings(&bs, 0, Vec::new(), &body)
    }

    fn bind_lam_bindings(
        &mut self,
        bs: &[a::LamBinding],
        i: usize,
        mut acc: Vec<c::LamBinding>,
        body: &a::Expr,
    ) -> TCM<c::Expr> {
        if i == bs.len() {
            let b = self.expr_top(body)?;
            let r = c::Expr::make_lam(Range::None, acc, b);
            return Ok(self.bracket(fx::lam_brackets, r));
        }
        let saved = self.prec.clone();
        match make_domain_free(&bs[i]) {
            a::LamBinding::DomainFree(df) => {
                if !df.tactic.is_empty() {
                    return Err(ni("printing a lambda binder with a tactic"));
                }
                let x = force_name_if_hidden(&df.binder);
                let name = x.thing.thing.name.0.clone();
                let r = self.bind_name(&name, |me, y| {
                    let cb = c::Binder::new(c::BoundName::from_name(y));
                    acc.push(c::LamBinding::DomainFree(Box::new(Arg::new(
                        x.info.clone(),
                        Named::new(x.thing.name.clone(), cb),
                    ))));
                    me.prec = saved.clone();
                    me.bind_lam_bindings(bs, i + 1, acc, body)
                });
                r
            }
            a::LamBinding::DomainFull(tb) => {
                let saved2 = saved.clone();
                self.bind_typed_binding(&tb, move |me, ctb| {
                    let mut acc = acc;
                    if let Some(ctb) = ctb {
                        acc.push(c::LamBinding::DomainFull(Box::new(ctb)));
                    }
                    me.prec = saved2;
                    me.bind_lam_bindings(bs, i + 1, acc, body)
                })
            }
        }
    }

    /// `abstractToConcrete_` of a typed binding on its own, as `prettyA
    /// (A.mkTBind r xs e)` prints one (`Rules/Term.hs:413`): the binding as
    /// [`Self::bind_typed_binding`] makes it, its names bound for nothing.
    pub fn typed_binding_top(&mut self, tb: &a::TypedBinding) -> TCM<c::TypedBinding> {
        self.bind_typed_binding(tb, |_, ctb| ctb.ok_or_else(|| ni("printing an empty binding")))
    }

    /// `bindToConcrete (A.TBind r t xs e)`.
    fn bind_typed_binding<R>(
        &mut self,
        tb: &a::TypedBinding,
        k: impl FnOnce(&mut Self, Option<c::TypedBinding>) -> TCM<R>,
    ) -> TCM<R> {
        let a::TypedBinding::TBind(tb) = tb else {
            return Err(ni("printing a let-telescope"));
        };
        if !tb.info.tactic.is_empty() {
            return Err(ni("printing a binder with a tactic"));
        }
        let xs: Vec<NamedArg<a::Binder>> =
            tb.names.iter().map(force_name_if_hidden).collect();
        self.bind_binders(&xs, 0, Vec::new(), &tb.ty, tb.info.finite, k)
    }

    fn bind_binders<R>(
        &mut self,
        xs: &[NamedArg<a::Binder>],
        i: usize,
        mut acc: Vec<NamedArg<c::Binder>>,
        ty: &a::Expr,
        finite: bool,
        k: impl FnOnce(&mut Self, Option<c::TypedBinding>) -> TCM<R>,
    ) -> TCM<R> {
        if i == xs.len() {
            let e = self.expr_top(ty)?;
            for b in &mut acc {
                b.thing.thing.name.is_finite = finite;
            }
            let Some(binders) = List1::from_vec(acc) else {
                return k(self, None);
            };
            let ctb = c::TypedBinding::TBind(Range::None, Box::new(c::TBind { binders, ty: e }));
            return k(self, Some(ctb));
        }
        if xs[i].thing.thing.pattern.is_some() {
            return Err(ni("printing a pattern binder"));
        }
        let x = xs[i].clone();
        let name = x.thing.thing.name.0.clone();
        let saved = self.prec.clone();
        self.bind_name(&name, move |me, y| {
            acc.push(Arg::new(
                x.info.clone(),
                Named::new(x.thing.name.clone(), c::Binder::new(c::BoundName::from_name(y))),
            ));
            me.prec = saved;
            me.bind_binders(xs, i + 1, acc, ty, finite, k)
        })
    }

    /// The `A.Pi` case: `piTel` merges nested `Pi`s into one telescope.
    fn pi(&mut self, e: &a::Expr) -> TCM<c::Expr> {
        let mut tel: Vec<a::TypedBinding> = Vec::new();
        let mut cur = e;
        while let a::Expr::Pi(p) = cur {
            tel.extend(p.telescope.iter().cloned());
            cur = &p.body;
        }
        let body = cur.clone();
        let r = self.bind_tel(&tel, 0, Vec::new(), &body)?;
        Ok(self.bracket(fx::pi_brackets, r))
    }

    fn bind_tel(
        &mut self,
        tel: &[a::TypedBinding],
        i: usize,
        mut acc: Vec<c::TypedBinding>,
        body: &a::Expr,
    ) -> TCM<c::Expr> {
        if i == tel.len() {
            let b = self.expr_top(body)?;
            return Ok(c::Expr::make_pi(acc.into_boxed_slice(), b));
        }
        let saved = self.prec.clone();
        self.bind_typed_binding(&tel[i], move |me, ctb| {
            if let Some(ctb) = ctb {
                acc.push(ctb);
            }
            me.prec = saved;
            me.bind_tel(tel, i + 1, acc, body)
        })
    }

    /* ------------------------------------------------------------------ */
    /* Patterns and left-hand sides                                        */
    /* ------------------------------------------------------------------ */

    /// `unqualifyOutOfScopeNames` (`abstractToConcreteUnqualify`, which
    /// `prettyAUnqualify` uses for `Cmd_make_case`'s clauses).
    pub fn set_unqualify_out_of_scope(&mut self, b: bool) {
        self.unqualify_out_of_scope = b;
    }

    /// `bindName' x`, kept for the rest of this printer's life: "do not care
    /// whether name is already taken".
    fn bind_name_forced(&mut self, x: &AName) {
        pick_concrete_name(self.concrete_names, x, x.concrete.clone());
        if !c::name::IsNoName::is_no_name(&x.concrete) {
            self.taken_var_names.push(x.clone());
            self.locals.insert(0, (x.concrete.clone(), x.clone()));
        }
    }

    /// `bindName x`, kept for the rest of this printer's life.
    fn bind_name_kept(&mut self, x: &AName) -> CName {
        let y = self.to_concrete_binder_name(x);
        self.taken_var_names.push(x.clone());
        self.locals.insert(0, (y.clone(), x.clone()));
        y
    }

    fn enter(&mut self) -> TCM<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.depth -= 1;
            return Err(ni("printing a pattern nested deeper than the printer's bound"));
        }
        Ok(())
    }

    /// Pass 1 (`UserPattern`, issue #2729): bind the variables the user
    /// wrote, leaving the ones a case split made for pass 2.
    fn user_pattern(&mut self, p: &mut a::Pattern) -> TCM<()> {
        use agda_syntax::common::ConOrigin;
        use agda_syntax::concrete::name::{LensInScope, NameInScope};
        self.enter()?;
        let r = (|| -> TCM<()> {
            match p {
                a::Pattern::VarP(bx) => {
                    let x = bx.0.clone();
                    if x.concrete.is_in_scope() == NameInScope::InScope {
                        self.bind_name_forced(&x);
                    } else {
                        let y = self.bind_name_kept(&x);
                        bx.0.concrete = y;
                    }
                }
                a::Pattern::ConP(cp) => {
                    if cp.info.origin != ConOrigin::ConOSplit {
                        for np in cp.args.iter_mut() {
                            if np.info.origin != Origin::CaseSplit {
                                self.user_pattern(&mut np.thing.thing)?;
                            }
                        }
                    }
                }
                a::Pattern::DefP(dp) => {
                    for np in dp.args.iter_mut() {
                        if np.info.origin != Origin::CaseSplit {
                            self.user_pattern(&mut np.thing.thing)?;
                        }
                    }
                }
                a::Pattern::AsP(ap) => {
                    let x = ap.name.0.clone();
                    self.bind_name_forced(&x);
                    self.user_pattern(&mut ap.pattern)?;
                }
                a::Pattern::WithP(w) => self.user_pattern(&mut w.pattern)?,
                // `A.RecP kwr i args | conPatOrigin i == ConOSplit -> ret p |
                // otherwise -> bindToConcrete ((map . fmap) UserPattern args)`.
                a::Pattern::RecP(rp) => {
                    if rp.info.origin != ConOrigin::ConOSplit {
                        for fa in rp.fields.iter_mut() {
                            self.user_pattern(&mut fa.expr)?;
                        }
                    }
                }
                a::Pattern::PatternSynP(_) | a::Pattern::EqualP(_) => {
                    return Err(ni("printing a pattern-synonym or face pattern"))
                }
                a::Pattern::WildP(_)
                | a::Pattern::ProjP(_)
                | a::Pattern::AbsurdP(_)
                | a::Pattern::LitP(_)
                | a::Pattern::DotP(_) => {}
            }
            Ok(())
        })();
        self.depth -= 1;
        r
    }

    /// Pass 2a (`SplitPattern`): find the patterns a case split made, and
    /// freshen-and-bind their variables (pass 2b).
    fn split_pattern(&mut self, p: &mut a::Pattern) -> TCM<()> {
        use agda_syntax::common::ConOrigin;
        self.enter()?;
        let r = (|| -> TCM<()> {
            match p {
                a::Pattern::ConP(cp) => {
                    let split = cp.info.origin == ConOrigin::ConOSplit;
                    for np in cp.args.iter_mut() {
                        if split || np.info.origin == Origin::CaseSplit {
                            self.binding_pattern(&mut np.thing.thing)?;
                        } else {
                            self.split_pattern(&mut np.thing.thing)?;
                        }
                    }
                }
                a::Pattern::DefP(dp) => {
                    for np in dp.args.iter_mut() {
                        if np.info.origin == Origin::CaseSplit {
                            self.binding_pattern(&mut np.thing.thing)?;
                        } else {
                            self.split_pattern(&mut np.thing.thing)?;
                        }
                    }
                }
                // `A.RecP kwr i args | conPatOrigin i == ConOSplit ->
                // bindToConcrete ((map . fmap) BindingPat args) | otherwise ->
                // bindToConcrete ((map . fmap) SplitPattern args)`.
                a::Pattern::RecP(rp) => {
                    let split = rp.info.origin == ConOrigin::ConOSplit;
                    for fa in rp.fields.iter_mut() {
                        if split {
                            self.binding_pattern(&mut fa.expr)?;
                        } else {
                            self.split_pattern(&mut fa.expr)?;
                        }
                    }
                }
                a::Pattern::AsP(ap) => self.split_pattern(&mut ap.pattern)?,
                a::Pattern::WithP(w) => self.split_pattern(&mut w.pattern)?,
                _ => {}
            }
            Ok(())
        })();
        self.depth -= 1;
        r
    }

    /// Pass 2b (`BindingPattern`): freshen and bind every variable.
    fn binding_pattern(&mut self, p: &mut a::Pattern) -> TCM<()> {
        self.enter()?;
        let r = (|| -> TCM<()> {
            match p {
                a::Pattern::VarP(bx) => {
                    let x = bx.0.clone();
                    let y = self.bind_name_kept(&x);
                    bx.0.concrete = y;
                }
                a::Pattern::ConP(cp) => {
                    for np in cp.args.iter_mut() {
                        self.binding_pattern(&mut np.thing.thing)?;
                    }
                }
                a::Pattern::DefP(dp) => {
                    for np in dp.args.iter_mut() {
                        self.binding_pattern(&mut np.thing.thing)?;
                    }
                }
                a::Pattern::RecP(rp) => {
                    for fa in rp.fields.iter_mut() {
                        self.binding_pattern(&mut fa.expr)?;
                    }
                }
                a::Pattern::AsP(ap) => {
                    let x = ap.name.0.clone();
                    let y = self.bind_name_kept(&x);
                    ap.name.0.concrete = y;
                    self.binding_pattern(&mut ap.pattern)?;
                }
                a::Pattern::WithP(w) => self.binding_pattern(&mut w.pattern)?,
                _ => {}
            }
            Ok(())
        })();
        self.depth -= 1;
        r
    }

    /// `bracketP_ par m`.
    fn bracket_p(&self, par: impl FnOnce(&PrecedenceStack) -> bool, p: c::Pattern) -> c::Pattern {
        if par(&self.prec) {
            let r = p.range();
            c::Pattern::ParenP(r, Box::new(p))
        } else {
            p
        }
    }

    /// `toConcrete (Arg i p) = Arg i <$> toConcreteHiding i p`.
    fn named_arg_p(&mut self, np: &NamedArg<a::Pattern>) -> TCM<NamedArg<c::Pattern>> {
        let p = match np.info.hiding {
            Hiding::NotHidden => self.pattern(&np.thing.thing)?,
            _ => self.with_prec(Precedence::TopCtx, |me| me.pattern(&np.thing.thing))?,
        };
        Ok(Arg::new(np.info.clone(), Named::new(np.thing.name.clone(), p)))
    }

    /// `toConcrete` of a pattern at the current precedence, with no binding
    /// pass: `prettyA p` (`Pretty/Call.hs:63`'s `CheckPattern`).
    pub fn pattern_at_scope(&mut self, p: &a::Pattern) -> TCM<c::Pattern> {
        self.pattern(p)
    }

    /// `instance ToConcrete A.Pattern`'s `toConcrete`, after the binding
    /// passes.
    fn pattern(&mut self, p: &a::Pattern) -> TCM<c::Pattern> {
        self.enter()?;
        let r = self.pattern_(p);
        self.depth -= 1;
        r
    }

    fn pattern_(&mut self, p: &a::Pattern) -> TCM<c::Pattern> {
        match p {
            a::Pattern::VarP(bx) => {
                let y = self.to_concrete_name(&bx.0);
                Ok(c::Pattern::IdentP(true, Box::new(CQName::QName(y))))
            }
            a::Pattern::WildP(i) => Ok(c::Pattern::WildP(i.0.clone())),
            a::Pattern::ConP(cp) => self.try_op_p(Some(p), cp.name.head_amb_q(), true, &cp.args),
            a::Pattern::DefP(dp) => self.try_op_p(Some(p), dp.name.head_amb_q(), false, &dp.args),
            // `A.PatternSynP i n args -> tryOp (headAmbQ n) (A.PatternSynP i n) args`.
            a::Pattern::PatternSynP(sp) => self.try_op_p(Some(p), sp.name.head_amb_q(), true, &sp.args),
            a::Pattern::ProjP(pp) => {
                let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, pp.name.head_amb_q())?;
                if pp.origin == agda_syntax::common::ProjOrigin::ProjPrefix {
                    Ok(c::Pattern::IdentP(true, Box::new(q)))
                } else {
                    Ok(c::Pattern::DotP(
                        Default::default(),
                        Box::new(c::DotP {
                            range: Range::None,
                            proj: c::IsProjectionPattern::CouldBeProjectionPattern,
                            expr: known_ident(q),
                        }),
                    ))
                }
            }
            a::Pattern::AsP(ap) => {
                let y = self.to_concrete_name(&ap.name.0);
                let q = self.with_prec(Precedence::ARGUMENT_CTX, |me| me.pattern(&ap.pattern))?;
                Ok(c::Pattern::AsP(
                    ap.info.0.clone(),
                    Box::new(c::AsP { name: y, pattern: q }),
                ))
            }
            a::Pattern::AbsurdP(i) => Ok(c::Pattern::AbsurdP(i.0.clone())),
            a::Pattern::LitP(l) => match &l.literal {
                // `A.LitP i (LitQName x) -> do x <- lookupQName AmbiguousNothing x;
                // bracketP_ appBrackets $ return $ C.AppP (C.QuoteP (getRange i))
                // (defaultNamedArg (C.IdentP True x))` (`AbstractToConcrete.hs:1586`).
                Literal::LitQName(x) => {
                    let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousNothing, x)?;
                    let r = l.info.0.clone();
                    let p = c::Pattern::AppP(Box::new(c::AppP {
                        fun: c::Pattern::QuoteP(r),
                        arg: agda_syntax::common::default_named_arg(c::Pattern::IdentP(true, Box::new(q))),
                    }));
                    Ok(self.bracket_p(fx::app_brackets, p))
                }
                lit => Ok(c::Pattern::LitP(l.info.0.clone(), Box::new(lit.clone()))),
            },
            a::Pattern::DotP(dp) => {
                let r = dp.info.0.clone();
                // #3130: `.p` is printed `.(p)` when `p` is a projection.
                if let a::Expr::Proj(_) = strip(&dp.expr) {
                    let e = self.expr_top(&dp.expr)?;
                    return Ok(c::Pattern::DotP(
                        Default::default(),
                        Box::new(c::DotP {
                            range: r.clone(),
                            proj: c::IsProjectionPattern::CannotBeProjectionPattern,
                            expr: c::Expr::Paren(r, Box::new(e)),
                        }),
                    ));
                }
                // #3491: `.v` is printed `.(v)` when a field of the same name is
                // in scope.
                if let a::Expr::Var(v) = strip(&dp.expr) {
                    let cn = self.to_concrete_name(v);
                    let found: Vec<agda_syntax::abstract_syntax::name::AbstractName> =
                        self.scope.scope_lookup(&CQName::QName(cn));
                    let fld = found
                        .iter()
                        .any(|an| an.kind == agda_syntax::abstract_syntax::name::KindOfName::FldName);
                    if fld {
                        let e = self.expr(&dp.expr)?;
                        return Ok(c::Pattern::DotP(
                            Default::default(),
                            Box::new(c::DotP {
                                range: r.clone(),
                                proj: c::IsProjectionPattern::CannotBeProjectionPattern,
                                expr: c::Expr::Paren(r, Box::new(e)),
                            }),
                        ));
                    }
                }
                // `printDotDefault`: `._` prints as `_`.
                let e = self.expr_ctx(Precedence::DotPatternCtx, &dp.expr)?;
                if let c::Expr::Underscore(..) = e {
                    return Ok(c::Pattern::WildP(r));
                }
                Ok(c::Pattern::DotP(
                    Default::default(),
                    Box::new(c::DotP {
                        range: r,
                        proj: c::IsProjectionPattern::CannotBeProjectionPattern,
                        expr: e,
                    }),
                ))
            }
            // `A.WithP i p -> C.WithP (getRange i) <$> toConcreteCtx
            // WithArgCtx p`.
            a::Pattern::WithP(w) => {
                let p = self.with_prec(Precedence::WithArgCtx, |me| me.pattern(&w.pattern))?;
                Ok(c::Pattern::WithP(w.info.0.clone(), Box::new(p)))
            }
            // `A.RecP kwr i as -> C.RecP kwr (getRange i) <$> mapM (traverse
            // toConcrete) as`: no brackets, and the fields at the ambient
            // precedence.
            a::Pattern::RecP(rp) => {
                let mut fs = Vec::with_capacity(rp.fields.len());
                for fa in rp.fields.iter() {
                    let q = self.pattern(&fa.expr)?;
                    fs.push(c::FieldAssignment { name: fa.name.clone(), expr: q });
                }
                Ok(c::Pattern::RecP(
                    rp.kw.clone(),
                    Box::new(c::RecP { range: rp.info.info.0.clone(), fields: fs.into_boxed_slice() }),
                ))
            }
            a::Pattern::EqualP(_) => Err(ni("printing a face pattern")),
        }
    }

    /// `tryOp x f args`.
    ///
    /// `whole` is `f args`, the pattern `tryToRecoverPatternSynP` matches;
    /// `None` for a clause's left-hand side (a `DefP`, which no synonym
    /// matches).
    fn try_op_p(
        &mut self,
        whole: Option<&a::Pattern>,
        x: &AQName,
        is_con: bool,
        args: &[NamedArg<a::Pattern>],
    ) -> TCM<c::Pattern> {
        // `tryToRecoverPatternSynP (f args) $ …`.
        if let Some(p) = whole {
            if let Some(r) = self.try_recover_pattern_syn_p(p)? {
                return Ok(r);
            }
        }
        // "To prevent failing of tryToRecoverOpAppP for overapplied operators,
        // we take off the exceeding arguments first and apply them pointwise
        // with C.AppP later."
        let holes = x.name.concrete.name_parts().iter().filter(|p| p.is_hole()).count();
        let n1 = holes.min(args.len());
        let (args1, args2) = args.split_at(n1);
        let r = if args2.is_empty() {
            self.try_recover_op_app_p(x, is_con, args1)?
        } else {
            self.with_prec(Precedence::FunctionCtx, |me| me.try_recover_op_app_p(x, is_con, args1))?
        };
        match r {
            Some(c) => self.apply_to_p(args2, c),
            None => {
                let q = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, x)?;
                self.apply_to_p(args, c::Pattern::IdentP(true, Box::new(q)))
            }
        }
    }

    /// `applyTo args c = bracketP_ (appBracketsArgs args) $ foldl C.AppP c
    /// <$> (mapM avoidPun =<< toConcreteCtx argumentCtx_ args)`.
    fn apply_to_p(&mut self, args: &[NamedArg<a::Pattern>], c0: c::Pattern) -> TCM<c::Pattern> {
        if args.is_empty() {
            return Ok(c0);
        }
        let cargs = self.with_prec(Precedence::ARGUMENT_CTX, |me| {
            args.iter().map(|a| me.named_arg_p(a)).collect::<TCM<Vec<_>>>()
        })?;
        let mut p = c0;
        for a in cargs {
            let a = self.avoid_pun(a);
            p = c::Pattern::AppP(Box::new(c::AppP { fun: p, arg: a }));
        }
        Ok(self.bracket_p(fx::app_brackets, p))
    }

    /// `avoidPun` (`AbstractToConcrete.hs:1660`): if `--hidden-argument-puns`
    /// is active, `{x}` is replaced by `{(x)}` and `⦃ x ⦄` by `⦃ (x) ⦄`.
    fn avoid_pun(&self, mut arg: NamedArg<c::Pattern>) -> NamedArg<c::Pattern> {
        if self.hidden_argument_puns
            && arg.info.hiding != Hiding::NotHidden
            && arg.thing.name.is_none()
            && matches!(arg.thing.thing, c::Pattern::IdentP(..))
        {
            let r = arg.thing.thing.range();
            arg.thing.thing = c::Pattern::ParenP(r, Box::new(arg.thing.thing));
        }
        arg
    }

    /// `tryToRecoverOpAppP`, through `recoverOpApp` with no sections.
    fn try_recover_op_app_p(
        &mut self,
        x: &AQName,
        is_con: bool,
        args: &[NamedArg<a::Pattern>],
    ) -> TCM<Option<c::Pattern>> {
        let _ = is_con;
        if args.is_empty() || !args.iter().all(|a| a.info.hiding == Hiding::NotHidden) {
            return Ok(None);
        }
        let n = x.name.clone();
        let cx = self.lookup_qname(AllowAmbiguousNames::AmbiguousConProjs, x)?;
        let fixity = self.resolve_fixity(&cx, &n);
        let xs = cx.unqualify();
        let parts = xs.name_parts();
        let holes = parts.iter().filter(|p| p.is_hole()).count();
        if args.len() != holes {
            return Ok(None);
        }
        let first_hole = parts.head().is_hole();
        let last_hole = parts.last().is_hole();
        let k = args.len();
        let mut ps: Vec<c::Pattern> = Vec::with_capacity(k);
        let r = if first_hole && last_hole {
            if k < 2 {
                return Ok(None);
            }
            let an = &args[k - 1];
            ps.push(self.with_prec(Precedence::LeftOperandCtx(fixity.clone()), |me| {
                me.pattern(&args[0].thing.thing)
            })?);
            for a in &args[1..k - 1] {
                ps.push(self.with_prec(Precedence::InsideOperandCtx, |me| me.pattern(&a.thing.thing))?);
            }
            let paren = fx::ParenPreference::PreferParen;
            ps.push(self.with_prec(Precedence::RightOperandCtx(fixity.clone(), paren), |me| {
                me.pattern(&an.thing.thing)
            })?);
            let r = c_op_app_p(&cx, &n, ps);
            self.bracket_p(|st| fx::op_brackets_lam(false, &fixity, st), r)
        } else if last_hole {
            let an = &args[k - 1];
            for a in &args[..k - 1] {
                ps.push(self.with_prec(Precedence::InsideOperandCtx, |me| me.pattern(&a.thing.thing))?);
            }
            let paren = fx::ParenPreference::PreferParen;
            ps.push(self.with_prec(Precedence::RightOperandCtx(fixity.clone(), paren), |me| {
                me.pattern(&an.thing.thing)
            })?);
            let r = c_op_app_p(&cx, &n, ps);
            self.bracket_p(|st| fx::op_brackets_lam(false, &fixity, st), r)
        } else if first_hole {
            ps.push(self.with_prec(Precedence::LeftOperandCtx(fixity.clone()), |me| {
                me.pattern(&args[0].thing.thing)
            })?);
            for a in &args[1..] {
                ps.push(self.with_prec(Precedence::InsideOperandCtx, |me| me.pattern(&a.thing.thing))?);
            }
            let r = c_op_app_p(&cx, &n, ps);
            self.bracket_p(|st| fx::op_brackets(&fixity, st), r)
        } else {
            for a in args {
                ps.push(self.with_prec(Precedence::InsideOperandCtx, |me| me.pattern(&a.thing.thing))?);
            }
            let r = c_op_app_p(&cx, &n, ps);
            self.bracket_p(fx::round_fix_brackets, r)
        };
        Ok(Some(r))
    }

    /// `bindToConcrete (A.LHS i (LHSHead f ps))` and `toConcrete`: the
    /// left-hand side `f ps` of a clause, binding its variables.
    pub fn lhs(&mut self, f: &AQName, ps: &[NamedArg<a::Pattern>]) -> TCM<c::Pattern> {
        // `spineToLhs` then `lhsCoreToPattern`: a projection written prefix,
        // or an operator projection with all its arguments, heads a new
        // `DefP` whose first argument is the left-hand side so far
        // (`LHSProj d (setNamedArg np core) []`); a postfix one stays a
        // pattern of the current head.
        let mut core = a::Pattern::DefP(Box::new(a::pat::DefP {
            info: agda_syntax::info::pat_no_range(),
            name: a::AmbiguousQName::unambiguous(f.clone()),
            args: Box::new([]),
        }));
        for (k, np) in ps.iter().enumerate() {
            let rest = ps.len() - k - 1;
            if let a::Pattern::ProjP(pp) = &np.thing.thing {
                let d = pp.name.head_amb_q().clone();
                let nh = d.name.concrete.name_parts().iter().filter(|p| p.is_hole()).count();
                if pp.origin == agda_syntax::common::ProjOrigin::ProjPrefix || (nh > 0 && nh <= 1 + rest) {
                    let arg = Arg::new(np.info.clone(), Named::new(np.thing.name.clone(), core));
                    core = a::Pattern::DefP(Box::new(a::pat::DefP {
                        info: agda_syntax::info::pat_no_range(),
                        name: a::AmbiguousQName::unambiguous(d),
                        args: Box::new([arg]),
                    }));
                    continue;
                }
            }
            if let a::Pattern::DefP(dp) = &mut core {
                let mut v = std::mem::take(&mut dp.args).into_vec();
                v.push(np.clone());
                dp.args = v.into_boxed_slice();
            }
        }
        // `bindToConcreteCtx TopCtx lhscore`: the binding passes of the
        // `DefP`'s arguments.
        let a::Pattern::DefP(mut dp) = core else {
            return Err(ni("lhsCoreToPattern did not make a DefP (__IMPOSSIBLE__)"));
        };
        for np in dp.args.iter_mut() {
            if np.info.origin != Origin::CaseSplit {
                self.user_pattern(&mut np.thing.thing)?;
            }
        }
        for np in dp.args.iter_mut() {
            if np.info.origin == Origin::CaseSplit {
                self.binding_pattern(&mut np.thing.thing)?;
            } else {
                self.split_pattern(&mut np.thing.thing)?;
            }
        }
        let head = dp.name.head_amb_q().clone();
        self.with_prec(Precedence::TopCtx, |me| me.try_op_p(None, &head, false, &dp.args))
    }
}

/* ---------------------------------------------------------------------- */
/* Helpers                                                                 */
/* ---------------------------------------------------------------------- */

/// The raw spelling of a name's parts, standing in for `NameParts` as a set
/// key (`takenDefNames`).
fn parts_key(n: &CName) -> String {
    n.name_parts()
        .iter()
        .map(|p| match p {
            c::name::NamePart::Hole => "_".to_owned(),
            c::name::NamePart::Id(s) => agda_utils::resolve(*s).to_string(),
        })
        .collect::<Vec<_>>()
        .join("\u{0}")
}

/// `pickConcreteName x y`.
fn pick_concrete_name(m: &mut FxHashMap<NameId, Vec<CName>>, x: &AName, y: CName) {
    m.entry(x.id).or_default().push(y);
}

/// Was `n` made by the scope or type checker rather than written by the
/// user?  A user's identifier never starts with `.` (that is a dot pattern or
/// a postfix projection to the lexer), so every `.`-name is generated:
/// `extendedLambdaName`, `absurdLambdaName` (`Monad/Base.hs:7233`), the
/// `.#M-i` modules of `import M args` (`ConcreteToAbstract.hs` `mkFresh`) and
/// `generalize`'s `.GeneralizeTel`/`.generalizedField-`.  The rest are this
/// port's spellings of upstream's generated names: with-functions (`with-N`,
/// `-rewriteN`, `-invertN`, `withFunctionName`), the `hole` of
/// with-abstraction, coinduction's `♯-` functions and the cubical
/// `hcomp-D`/`transpX-D`.  An anonymous module (`_`, `NoName`) also counts.
pub fn is_generated_name(n: &CName) -> bool {
    match n {
        CName::NoName { .. } => true,
        CName::Name { .. } => {
            let s = n.to_string();
            s.starts_with('.')
                || s.starts_with("with-")
                || s.starts_with("-rewrite")
                || s.starts_with("-invert")
                || s.starts_with("hcomp-")
                || s.starts_with("transpX-")
                || s.ends_with('-')
                || s == "hole"
        }
    }
}

/// `withFunctionName s = do NameId i _ <- fresh; qualifyName_ =<< freshName_
/// (s ++ show i)` (`ConcreteToAbstract.hs:3532`): is `x` such a name, spelled
/// with the number minted just before its own (`freshName_` mints the next),
/// and is that number upstream's
/// ([`agda_syntax::abstract_syntax::name::name_number_is_upstreams`])?
fn is_faithful_with_function_name(x: &AName) -> bool {
    let s = x.concrete.to_string();
    let Some(i) = x.id.0.checked_sub(2) else { return false };
    ["with-", "-rewrite", "-invert"]
        .iter()
        .any(|p| s.strip_prefix(p).is_some_and(|n| n == i.to_string()))
        && agda_syntax::abstract_syntax::name::name_number_is_upstreams(agda_syntax::common::NameId(i, x.id.1))
}

fn set_not_in_scope_q(q: CQName) -> CQName {
    use agda_syntax::concrete::name::LensInScope;
    q.set_not_in_scope()
}

/// `knownIdent`: the aspects are printing-only and are dropped by the plain
/// renderer.
fn known_ident(q: CQName) -> c::Expr {
    c::Expr::KnownIdent(Box::new(Aspects::default()), Box::new(q))
}

/// `knownIdent nk a`, with `nameAspects False nk a` computed by the caller.
fn known_ident_(asp: Aspects, q: CQName) -> c::Expr {
    c::Expr::KnownIdent(Box::new(asp), Box::new(q))
}

/// `addSuffixConcrete' glyphMode i`.
fn add_suffix_concrete(unicode: bool, i: u64, q: CQName) -> CQName {
    let suffix = if unicode {
        c::name::Suffix::Subscript(i)
    } else {
        c::name::Suffix::Index(i)
    };
    map_unqualified(q, |n| {
        n.map_last_id_part(|s| {
            let (root, _) = c::name::suffix_view(s);
            c::name::add_suffix(root, suffix)
        })
    })
}

/// `over C.lensQNameName f`.
fn map_unqualified(q: CQName, f: impl FnOnce(CName) -> CName) -> CQName {
    match q {
        CQName::QName(x) => CQName::QName(f(x)),
        CQName::Qual(m, rest) => CQName::Qual(m, std::sync::Arc::new(map_unqualified(std::sync::Arc::unwrap_or_clone(rest), f))),
    }
}

/// `prettyTCM (NamedMeta s x)`: `_` ++ `s` ++ `_n`, or `_n` alone.
///
/// `n` is the meta's number *as upstream would count it*: see
/// [`AbsToCon::meta_base`].
pub fn named_meta(s: Option<agda_utils::Symbol>, n: u64) -> String {
    let s = s.map(|s| agda_utils::resolve(s).to_string()).unwrap_or_default();
    if s.is_empty() || s == "_" {
        format!("_{n}")
    } else {
        format!("_{s}_{n}")
    }
}

/// `Hd`.
enum Hd {
    Var(AName),
    Def(AQName),
    Con(AQName),
}

/// `getHead`, seeing through scope annotations as `appView` does.
fn get_head(e: &a::Expr) -> Option<Hd> {
    match strip(e) {
        a::Expr::Var(x) => Some(Hd::Var((**x).clone())),
        a::Expr::Def_(d) if d.suffix == a::Suffix::NoSuffix => Some(Hd::Def(d.name.clone())),
        a::Expr::Proj(p) => Some(Hd::Def(p.name.head_amb_q().clone())),
        a::Expr::Con(c) => Some(Hd::Con(c.head_amb_q().clone())),
        // `getHead (A.PatternSyn n) = Just (HdSyn $ headAmbQ n)`, which
        // `tryToRecoverOpApp` prints as a constructor is (`doQNameHelper`).
        a::Expr::PatternSyn(n) => Some(Hd::Con(n.head_amb_q().clone())),
        _ => None,
    }
}

/// `getHead`, which (unlike `get_head`) does not look through `ScopedExpr`.
fn get_head_unscoped(e: &a::Expr) -> Option<Hd> {
    match e {
        a::Expr::ScopedExpr(_) => None,
        _ => get_head(e),
    }
}

fn strip(e: &a::Expr) -> &a::Expr {
    let mut e = e;
    while let a::Expr::ScopedExpr(s) = e {
        e = &s.expr;
    }
    e
}

/// `opApp r x n ps = C.OpAppP r x (singleton n) $ fmap (defaultNamedArg .
/// fromNoSection __IMPOSSIBLE__) ps` (`tryToRecoverOpAppP`).
fn c_op_app_p(x: &CQName, n: &AName, ps: Vec<c::Pattern>) -> c::Pattern {
    let args: Vec<NamedArg<c::Pattern>> =
        ps.into_iter().map(agda_syntax::common::default_named_arg).collect();
    let args = List1::from_vec(args).expect("an operator application has an argument");
    c::Pattern::OpAppP(
        Range::None,
        Box::new(c::OpAppP {
            name: x.clone(),
            names: List1::singleton(n.clone()),
            args,
        }),
    )
}

/// `cOpApp`.
fn c_op_app(aspects: Aspects, x: &CQName, n: &AName, es: Vec<Option<c::Expr>>) -> c::Expr {
    let x0 = x.unqualify();
    let k = es.len();
    let positions: Vec<PositionInName> = if x0.is_prefix() {
        let mut v = vec![PositionInName::Middle; k.saturating_sub(1)];
        v.push(PositionInName::End);
        v
    } else if x0.is_postfix() {
        let mut v = vec![PositionInName::Beginning];
        v.extend(std::iter::repeat_n(PositionInName::Middle, k.saturating_sub(1)));
        v
    } else if x0.is_infix() {
        let mut v = vec![PositionInName::Beginning];
        v.extend(std::iter::repeat_n(PositionInName::Middle, k.saturating_sub(2)));
        v.push(PositionInName::End);
        v
    } else {
        vec![PositionInName::Middle; k]
    };
    let args: Vec<NamedArg<MaybePlaceholder<c::OpApp<c::Expr>>>> = es
        .into_iter()
        .zip(positions)
        .map(|(e, pos)| match e {
            // `placeholder (YesSection, pos) = Placeholder pos`.
            None => agda_syntax::common::default_named_arg(MaybePlaceholder::Placeholder(pos)),
            Some(e) => {
                agda_syntax::common::default_named_arg(no_placeholder(c::OpApp::Ordinary(e)))
            }
        })
        .collect();
    let args = List1::from_vec(args).expect("an operator application has an argument");
    c::Expr::KnownOpApp(Box::new(c::KnownOpAppData {
        aspects,
        range: Range::None,
        name: x.clone(),
        names: List1::singleton(n.clone()),
        args,
    }))
}

/// `isLambda`.
fn is_lambda(e: &NamedArg<a::Expr>) -> bool {
    if e.info.hiding != Hiding::NotHidden {
        return false;
    }
    is_lambda_expr(&e.thing.thing)
}

fn is_lambda_expr(e: &a::Expr) -> bool {
    match strip(e) {
        a::Expr::Lam(_) | a::Expr::AbsurdLam(_) | a::Expr::ExtendedLam(_) => true,
        _ => false,
    }
}

/// The argument of `C.App`: a hidden or instance argument is wrapped as
/// `{e}`/`{{e}}` by `instance Pretty (NamedArg Expr)` already, so nothing is
/// done here.
fn hidden_arg_wrap(a: NamedArg<c::Expr>) -> NamedArg<c::Expr> {
    a
}

/// `makeDomainFree`: a typed binding whose type is a bare `_` with no meta
/// number prints as a domain-free one.
fn make_domain_free(b: &a::LamBinding) -> a::LamBinding {
    if let a::LamBinding::DomainFull(tb) = b {
        if let a::TypedBinding::TBind(t) = &**tb {
            if t.names.len() == 1 {
                if let a::Expr::Underscore(mi) = strip(&t.ty) {
                    if mi.number.is_none() {
                        return a::LamBinding::DomainFree(Box::new(a::binding::DomainFree {
                            tactic: t.info.tactic.clone(),
                            binder: t.names.head().clone(),
                        }));
                    }
                }
            }
        }
    }
    b.clone()
}

/// `forceNameIfHidden`: a hidden binder with no label is labelled with its
/// own name, so that renaming it is safe.
fn force_name_if_hidden(x: &NamedArg<a::Binder>) -> NamedArg<a::Binder> {
    if x.thing.name.is_some() || x.info.hiding == Hiding::NotHidden {
        return x.clone();
    }
    let mut x = x.clone();
    let raw = x.thing.thing.name.0.concrete.to_raw_name();
    x.thing.name = Some(agda_syntax::common::WithOrigin::new(
        Origin::Inserted,
        agda_syntax::common::Ranged::new(
            Range::None,
            agda_syntax::common::string_to_arg_name(&raw),
        ),
    ));
    x
}

/// `lamView` of the `A.Lam` case, dropping the hidden binders the machine
/// inserted (#3238).
fn lam_view_drop_inserted(e: &a::Expr) -> (Vec<a::LamBinding>, a::Expr) {
    let mut bs: Vec<a::LamBinding> = Vec::new();
    let mut cur = e.clone();
    // Upstream groups domain-free and domain-full binders into separate
    // runs; the grouping only matters for `makeDomainFree`/printing, which
    // treats each binding separately anyway, so one flat list is the same
    // `C.Lam`.
    loop {
        match cur {
            a::Expr::Lam(l) => {
                let a::expr::Lam { binding, body, .. } = *l;
                match &binding {
                    a::LamBinding::DomainFree(df) if is_inserted_hidden(&df.binder) => {}
                    a::LamBinding::DomainFull(tb) => match &**tb {
                        a::TypedBinding::TBind(t) => {
                            let kept: Vec<NamedArg<a::Binder>> = t
                                .names
                                .iter()
                                .filter(|x| !is_inserted_hidden(x))
                                .cloned()
                                .collect();
                            if let Some(names) = List1::from_vec(kept) {
                                let mut t2 = (**t).clone();
                                t2.names = names;
                                bs.push(a::LamBinding::DomainFull(Box::new(
                                    a::TypedBinding::TBind(Box::new(t2)),
                                )));
                            }
                        }
                        a::TypedBinding::TLet(_) => bs.push(binding.clone()),
                    },
                    _ => bs.push(binding.clone()),
                }
                cur = body;
            }
            a::Expr::ScopedExpr(s) => cur = s.expr,
            body => return (bs, body),
        }
    }
}

/// `isInsertedHidden`.
fn is_inserted_hidden(x: &NamedArg<a::Binder>) -> bool {
    x.info.origin == Origin::Inserted && x.info.get_hiding() == Hiding::Hidden
}

/* ---------------------------------------------------------------------- */
/* Clauses                                                                 */
/* ---------------------------------------------------------------------- */

/// What `instance ToConcrete A.RHS` returns: the right-hand side, the
/// `rewrite` equations, the `with` expressions and the with-clauses.
type ConcreteRhs = (c::RHS, Vec<c::RewriteEqn>, Vec<c::WithExpr>, Vec<c::Declaration>);

impl AbsToCon<'_> {
    /// `toConcrete` of an `A.SpineClause`, as `prettyA cl` of the
    /// `CheckClause` call needs it (`Pretty/Call.hs:47`):
    ///
    /// ```haskell
    /// toConcrete (A.Clause lhs _ rhs wh catchall) =
    ///     bindToConcrete lhs $ \case
    ///         C.LHS p _ _ -> do
    ///           bindToConcrete wh $ \ wh' -> do
    ///               (rhs', eqs, with, wcs) <- toConcreteTop rhs
    ///               return $ FunClause defaultArgInfo (C.LHS p eqs with) rhs' wh' catchall :| wcs
    /// ```
    ///
    /// (`AbstractToConcrete.hs:1236`.)  The result prints with `vcat`
    /// (`instance Pretty Declaration`'s `prettyList`).
    ///
    /// Refused: a clause with `where` declarations (`declsToConcrete`), an
    /// expanded ellipsis (`reintroduceEllipsis`), a named `with` expression
    /// and the `Invert`/`LeftLet` equations.
    pub fn spine_clause(&mut self, cl: &a::SpineClause) -> TCM<Vec<c::Declaration>> {
        if cl.lhs.info.ellipsis != agda_syntax::common::ExpandedEllipsis::NoEllipsis {
            return Err(ni("printing a clause with an expanded ellipsis"));
        }
        let p = self.lhs(&cl.lhs.def_name, &cl.lhs.pats)?;
        self.clause_rest(p, &cl.rhs, &cl.where_decls, &cl.catchall)
    }

    /// The same for an `A.Clause` (a with-clause): its `A.LHS` goes through
    /// `lhsCoreToPattern`, which is what [`AbsToCon::lhs`] does to a spine.
    fn core_clause(&mut self, cl: &a::Clause) -> TCM<Vec<c::Declaration>> {
        if cl.lhs.info.ellipsis != agda_syntax::common::ExpandedEllipsis::NoEllipsis {
            return Err(ni("printing a clause with an expanded ellipsis"));
        }
        let sp = a::pattern::lhs_core_to_spine(cl.lhs.core.clone());
        let p = self.lhs(&sp.qname, &sp.qnamed)?;
        self.clause_rest(p, &cl.rhs, &cl.where_decls, &cl.catchall)
    }

    fn clause_rest(
        &mut self,
        p: c::Pattern,
        rhs: &a::RHS,
        wh: &a::WhereDeclarations,
        catchall: &agda_syntax::common::Catchall,
    ) -> TCM<Vec<c::Declaration>> {
        if wh.decls.is_some() {
            return Err(ni("printing a clause with where declarations"));
        }
        let (rhs, eqs, with, wcs) = self.with_prec(Precedence::TopCtx, |me| me.rhs(rhs))?;
        let mut out = vec![c::Declaration::FunClause(Box::new(c::FunClause {
            info: agda_syntax::common::default_arg_info(),
            lhs: c::LHS {
                original_pattern: p,
                rewrite_eqn: eqs.into_boxed_slice(),
                with_expr: with.into_boxed_slice(),
            },
            rhs,
            where_clause: c::WhereClause::NoWhere,
            catchall: catchall.clone(),
        }))];
        out.extend(wcs);
        Ok(out)
    }

    /// `instance ToConcrete A.RHS` (`AbstractToConcrete.hs:1191`).
    fn rhs(&mut self, rhs: &a::RHS) -> TCM<ConcreteRhs> {
        self.enter()?;
        let r = self.rhs_(rhs);
        self.depth -= 1;
        r
    }

    fn rhs_(&mut self, rhs: &a::RHS) -> TCM<ConcreteRhs> {
        match rhs {
            // `A.RHS e (Just c) -> (C.RHS c, [], [], [])`: the expression as
            // the user wrote it.
            a::RHS::RHS(r) => match &r.concrete {
                Some(c) => Ok((c::RHS::RHS((**c).clone()), vec![], vec![], vec![])),
                None => Ok((c::RHS::RHS(self.expr(&r.expr)?), vec![], vec![], vec![])),
            },
            a::RHS::AbsurdRHS => Ok((c::RHS::AbsurdRHS, vec![], vec![], vec![])),
            // ```haskell
            // toConcrete (A.WithRHS _ es cs) = do
            //   es <- do es <- toConcrete es
            //            forM es $ \ (Named n e) -> do
            //              n <- traverse toConcrete n
            //              pure $ Named (C.boundName <$> n) e
            //   cs <- noTakenNames $ sconcat <$> toConcrete cs
            //   return (C.AbsurdRHS, [], List1.toList es, List1.toList cs)
            // ```
            a::RHS::WithRHS(w) => {
                let mut es = Vec::with_capacity(w.exprs.len());
                for e in w.exprs.iter() {
                    if e.name.is_some() {
                        return Err(ni("printing a named with expression"));
                    }
                    let ce = self.expr_hiding(e.thing.info.hiding, &e.thing.thing)?;
                    es.push(Named::new(None, Arg::new(e.thing.info.clone(), ce)));
                }
                // `noTakenNames`: `takenVarNames = Set.empty`; each clause's
                // bindings end with the clause.
                let taken = std::mem::take(&mut self.taken_var_names);
                let locals = self.locals.clone();
                let mut cs = Vec::new();
                let mut res = Ok(());
                for cl in w.clauses.iter() {
                    match self.core_clause(cl) {
                        Ok(ds) => cs.extend(ds),
                        Err(e) => {
                            res = Err(e);
                            break;
                        }
                    }
                    self.taken_var_names.clear();
                    self.locals = locals.clone();
                }
                self.taken_var_names = taken;
                self.locals = locals;
                res?;
                Ok((c::RHS::AbsurdRHS, vec![], es, cs))
            }
            // ```haskell
            // toConcrete (A.RewriteRHS xeqs _spats rhs wh) = do
            //   wh <- maybe (return []) toConcrete $ A.whereDecls wh
            //   (rhs, eqs', es, whs) <- toConcrete rhs
            //   unless (null eqs') __IMPOSSIBLE__
            //   eqs <- toConcrete xeqs
            //   return (rhs, eqs, es, wh ++ whs)
            // ```
            a::RHS::RewriteRHS(rw) => {
                if rw.where_decls.decls.is_some() {
                    return Err(ni("printing a clause with where declarations"));
                }
                let (rhs, eqs0, es, whs) = self.rhs(&rw.rhs)?;
                if !eqs0.is_empty() {
                    return Err(ni("a RewriteRHS inside a RewriteRHS (__IMPOSSIBLE__)"));
                }
                let mut eqs = Vec::with_capacity(rw.eqns.len());
                for eq in rw.eqns.iter() {
                    match eq {
                        // `Rewrite es -> Rewrite <$> mapM (toConcrete . (\ (_, e) -> ((),e))) es`,
                        // a pair, whose components are `toConcreteTop`.
                        agda_syntax::common::RewriteEqn::Rewrite(xs) => {
                            let mut ys = Vec::with_capacity(xs.len());
                            for (_, e) in xs.iter() {
                                ys.push(((), self.expr_top(e)?));
                            }
                            let Some(ys) = List1::from_vec(ys) else {
                                return Err(ni("an empty rewrite (__IMPOSSIBLE__)"));
                            };
                            eqs.push(agda_syntax::common::RewriteEqn::Rewrite(ys));
                        }
                        _ => return Err(ni("printing a `with p <- e` or `using` equation")),
                    }
                }
                Ok((rhs, eqs, es, whs))
            }
        }
    }
}
