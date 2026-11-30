//! Mirrors `Agda.Syntax.Scope.Operator`: computing the scope of the names that
//! are relevant to parsing some raw expression.
//!
//! # Deviation from the Haskell original
//!
//! `localNames` is `ScopeM ([QName], [NewNotation])` upstream, but the monad is
//! used only for a `reportS "scope.operators"` debug printout.  It is a pure
//! function here; a caller in the scope monad can do the reporting itself.
//!
//! [`OperatorScope`] itself is declared in [`super::base`], as upstream
//! declares it in `Scope.Base` and merely re-exports it here.

use super::base::{KindsOfNames, OperatorScope, Scope, ScopeInfo, CON_LIKE_NAME_KINDS};
use crate::abstract_syntax::name::{AbstractModule, AbstractName, KindOfName, Name};
use crate::common::{DisplayLHS, ExprKind};
use crate::concrete::name::{Name as CName, NameParts, QName as CQName};
use crate::notation::{merge_notations, names_to_notation, NewNotation, NotationPart};
use agda_utils::List1;
use super::pmap::PMap as OrdMap;
use std::collections::{BTreeMap, BTreeSet};

/// Looking up all name parts of a `QName`.  `namePartScopeLookup`.
pub fn name_part_scope_lookup(
    q: &CQName,
    scope: &ScopeInfo,
) -> Vec<OrdMap<CName, List1<AbstractName>>> {
    let all_scopes: Vec<Scope> = {
        let current = scope.module_scope(&scope.current).clone();
        let mut v = vec![current.clone()];
        v.extend(
            current
                .parents
                .iter()
                .map(|m| scope.module_scope(m).clone()),
        );
        v
    };

    // 1. Finding a name in the current scope and its parents.
    let mut out: Vec<OrdMap<CName, List1<AbstractName>>> = Vec::new();
    for s in &all_scopes {
        out.extend(find_name(scope, q, s));
    }

    // 2. Finding a name in the imports belonging to an initial part of the
    //    qualifier.
    for (m, x) in split_name(q) {
        for s in &all_scopes {
            if let Some(m) = s.imports.get(&m) {
                let s2 = scope.module_scope(m).clone().restrict_private();
                out.extend(find_name(scope, &x, &s2));
            }
        }
    }
    out
}

fn find_name(scope: &ScopeInfo, q0: &CQName, s: &Scope) -> Vec<OrdMap<CName, List1<AbstractName>>> {
    match q0 {
        CQName::QName(x) => {
            let mut out = Vec::new();
            for n in x.string_parts() {
                for ns in s.name_spaces.iter() {
                    if let Some(m) = ns.name_parts.get(&n) {
                        out.push(m.clone());
                    }
                }
            }
            out
        }
        CQName::Qual(x, q) => {
            let mut out = Vec::new();
            for (a, _) in s.find_name_in_scope::<AbstractModule>(x) {
                if let Some(s2) = scope.modules.get(&a.name) {
                    let s2 = s2.clone().restrict_private();
                    out.extend(find_name(scope, q, &s2));
                }
            }
            out
        }
    }
}

/// `splitName X.Y.Z = [(X, Y.Z), (X.Y, Z)]`.
fn split_name(q: &CQName) -> Vec<(CQName, CQName)> {
    match q {
        CQName::QName(_) => Vec::new(),
        CQName::Qual(x, q) => {
            let mut out = vec![(CQName::QName(x.clone()), (**q).clone())];
            out.extend(
                split_name(q)
                    .into_iter()
                    .map(|(m, r)| (CQName::Qual(x.clone(), std::sync::Arc::new(m)), r)),
            );
            out
        }
    }
}

/// `getOperatorScope`.
pub fn get_operator_scope(names: &BTreeSet<CQName>, scope: &ScopeInfo) -> OperatorScope {
    let name_list: Vec<CQName> = names.iter().cloned().collect();

    // Every name, and every individual identifier part of every name.
    let name_part_set: BTreeSet<NameParts> = {
        fn get_parts(q: &CQName) -> NameParts {
            match q {
                CQName::QName(x) => x.name_parts(),
                CQName::Qual(_, x) => get_parts(x),
            }
        }
        let mut acc = BTreeSet::new();
        for x in &name_list {
            let parts = get_parts(x);
            acc.insert(parts.clone());
            for p in parts.iter() {
                if let Some(s) = p.id() {
                    acc.insert(NameParts::singleton(crate::concrete::name::NamePart::Id(s)));
                }
            }
        }
        acc
    };

    // Look the name up as a full identifier.
    let mut full_name_lookups: Vec<(CQName, List1<AbstractName>)> = Vec::new();
    for qname in &name_list {
        let as_: Vec<AbstractName> = scope.scope_lookup(qname);
        if let Some(as_) = List1::from_vec(as_) {
            full_name_lookups.push((qname.clone(), as_));
        }
    }

    fn requalify(qn: &CQName, n: CName) -> CQName {
        match qn {
            CQName::QName(_) => CQName::QName(n),
            CQName::Qual(x, qn) => CQName::Qual(x.clone(), std::sync::Arc::new(requalify(qn, n))),
        }
    }

    // Look every part of a name up as an operator/notation part.
    let mut name_part_lookups: Vec<(CQName, List1<AbstractName>)> = Vec::new();
    for qname in &name_list {
        for m in name_part_scope_lookup(qname, scope) {
            for (name, as_) in m.iter() {
                name_part_lookups.push((requalify(qname, name.clone()), as_.clone()));
            }
        }
    }

    let (locals, has_local_op) = go_locals(&scope.locals, &name_part_set);

    if name_part_lookups.is_empty() && !has_local_op {
        OperatorScope {
            has_ops: false,
            scope: from_list_with_union(full_name_lookups),
            locals,
        }
    } else {
        let mut all = full_name_lookups;
        all.extend(name_part_lookups);
        OperatorScope {
            has_ops: true,
            scope: from_list_with_union(all),
            locals,
        }
    }
}

/// `Map.fromListWith (flip List1.union)`: earlier entries come first.
fn from_list_with_union(
    xs: Vec<(CQName, List1<AbstractName>)>,
) -> BTreeMap<CQName, List1<AbstractName>> {
    let mut m: BTreeMap<CQName, List1<AbstractName>> = BTreeMap::new();
    for (k, v) in xs {
        match m.remove(&k) {
            None => {
                m.insert(k, v);
            }
            Some(old) => {
                m.insert(k, super::base::list1_union(old, v));
            }
        }
    }
    m
}

/// `goLocals`: keep the local variables whose name, or one of whose operator
/// or notation parts, is relevant to the expression being parsed.  The `bool`
/// says whether any of the kept locals is an operator.
fn go_locals(
    ls: &super::base::LocalVars,
    name_part_set: &BTreeSet<NameParts>,
) -> (Vec<(CName, Name)>, bool) {
    fn go(
        ls: &[(CName, super::base::LocalVar)],
        seen: &mut BTreeSet<CName>,
        name_part_set: &BTreeSet<NameParts>,
    ) -> (Vec<(CName, Name)>, bool) {
        let Some(((x, a), rest)) = ls.split_first() else {
            return (Vec::new(), false);
        };
        if seen.contains(x) {
            return go(rest, seen, name_part_set);
        }
        let Some(a) = a.not_shadowed_local().cloned() else {
            return go(rest, seen, name_part_set);
        };
        let go_name_part = |p: &crate::concrete::name::NamePart| match p.id() {
            Some(s) => {
                name_part_set.contains(&NameParts::singleton(crate::concrete::name::NamePart::Id(s)))
            }
            None => false,
        };
        let go_not_part = |p: &NotationPart| match p {
            NotationPart::IdPart(s) => name_part_set.contains(&NameParts::singleton(
                crate::concrete::name::NamePart::Id(s.thing),
            )),
            _ => false,
        };
        let not = &a.fixity.notation;
        let parts = x.name_parts();
        let any_op = (parts.iter().any(|p| p.is_hole()) && parts.iter().any(go_name_part))
            || not.iter().any(go_not_part);
        let any_name = name_part_set.contains(&parts);
        seen.insert(x.clone());
        let (ls2, any_op2) = go(rest, seen, name_part_set);
        let any_op_out = any_op || any_op2;
        let mut out = Vec::with_capacity(ls2.len() + 1);
        if any_op || any_name {
            out.push((x.clone(), a));
        }
        out.extend(ls2);
        (out, any_op_out)
    }
    let mut seen = BTreeSet::new();
    go(ls, &mut seen, name_part_set)
}

/// `getDefinedNames'`: all defined names in scope and their
/// fixities/notations.
///
/// Overloaded names (constructors) can have several fixities/notations, which
/// are merged with [`merge_notations`] (Agda issue #1194).  A name is included
/// if *any* of its resolvents matches, not only the first, since one concrete
/// name can be both `defined` and `constructor` (issue #822).
pub fn get_defined_names_(
    f: impl Fn(&AbstractName) -> bool,
    op_scope: &OperatorScope,
) -> Vec<List1<NewNotation>> {
    op_scope
        .scope
        .iter()
        .filter(|(_, ds)| ds.iter().any(&f))
        .map(|(x, ds)| {
            merge_notations(
                ds.clone()
                    .map(|d| names_to_notation(x.clone(), d.name.name.clone())),
            )
        })
        .collect()
}

/// `getDefinedNames`.
pub fn get_defined_names(
    kinds: &KindsOfNames,
    op_scope: &OperatorScope,
) -> Vec<List1<NewNotation>> {
    get_defined_names_(|a| filter_by_kind(kinds, a), op_scope)
}

/// `filterByKind`.
pub fn filter_by_kind(kinds: &KindsOfNames, a: &AbstractName) -> bool {
    kinds.contains(a.kind)
}

/// `localNames`: all names (first component) and operators/notations (second
/// component) in scope.
///
/// For a pattern, only constructor-like names are returned.
pub fn local_names(
    k: ExprKind,
    top: Option<&CQName>,
    op_scope: &OperatorScope,
) -> (Vec<CQName>, Vec<NewNotation>) {
    // The filter for the names we consider.
    let kinds = {
        let mut ks = vec![KindOfName::FldName];
        ks.extend_from_slice(CON_LIKE_NAME_KINDS);
        KindsOfNames::some(ks)
    };
    let f = |a: &AbstractName| -> bool {
        match k {
            ExprKind::IsExpr => true,
            // #8228: non-constructor-like operators are useful in DISPLAY
            // pragmas.
            ExprKind::IsPattern(DisplayLHS::YesDisplayLHS) => true,
            ExprKind::IsPattern(DisplayLHS::NoDisplayLHS) => {
                // Issue #7722: return only the constructor-like operators,
                // otherwise the pattern parser blows up.  The name under
                // definition (`top`) is kept in regardless.
                let fk = filter_by_kind(&kinds, a);
                match top {
                    None => fk,
                    Some(y) => y.unqualify() == a.name.name.concrete || fk,
                }
            }
        }
    };

    let defs = get_defined_names_(f, op_scope);

    let local_nots: Vec<NewNotation> = op_scope
        .locals
        .iter()
        .map(|(x, y)| names_to_notation(CQName::QName(x.clone()), y.clone()))
        .collect();
    let local_names_: Vec<CQName> = local_nots.iter().map(|n| n.name.clone()).collect();
    let other_nots: Vec<NewNotation> = defs
        .into_iter()
        .flat_map(|ns| {
            ns.into_vec()
                .into_iter()
                .filter(|n| !local_names_.contains(&n.name))
        })
        .collect();

    let mut names = Vec::new();
    let mut notations = Vec::new();
    for n in local_nots.into_iter().chain(other_nots) {
        names.push(n.name.clone());
        if !n.notation.is_empty() {
            notations.push(n.use_default_fixity());
        }
    }
    (names, notations)
}

/// The kinds of names an operator scope must contain for a name to be usable
/// as a constructor in a pattern.  Shared with [`local_names`].
pub fn con_like_kinds_with_fields() -> KindsOfNames {
    let mut ks = vec![KindOfName::FldName];
    ks.extend_from_slice(CON_LIKE_NAME_KINDS);
    KindsOfNames::some(ks)
}

/* -------------------------------------------------------------------------- */
/* The seam to the mixfix operator parser                                     */
/* -------------------------------------------------------------------------- */

/// A [`ScopeInfo`] is what the mixfix operator parser wants to be told about.
///
/// Upstream there is no trait: `Agda.Syntax.Concrete.Operators` is in `ScopeM`
/// and calls `getOperatorScope`, `localNames` and `getDefinedNames` directly.
/// Here `concrete::operators` is monad-free and abstracts over its scope with
/// [`crate::concrete::operators::NotationsInScope`], so the three functions
/// above have to be *installed*
/// into it.  Without this impl the only implementor is the test mock inside
/// `concrete::operators`, and [`crate::concrete::operators::parse_application`]
/// cannot be called with a real scope at all.
///
/// Each method builds the [`OperatorScope`] it needs; `buildParsers` asks
/// [`ScopeInfo::prepare`] for a [`PreparedOperatorScope`] first, so that one
/// parser build computes it once, as upstream's does
/// (`Concrete/Operators.hs:541-546`).  Nothing is cached in `ScopeM`.
impl crate::concrete::operators::NotationsInScope for ScopeInfo {
    fn prepare<'s>(
        &'s self,
        names_in_expr: &BTreeSet<CQName>,
    ) -> Option<Box<dyn crate::concrete::operators::NotationsInScope + 's>> {
        Some(Box::new(PreparedOperatorScope {
            scope: self,
            names: names_in_expr.clone(),
            op: get_operator_scope(names_in_expr, self),
        }))
    }

    /// `osHasOps . getOperatorScope`.
    fn has_operators(&self, names_in_expr: &BTreeSet<CQName>) -> bool {
        get_operator_scope(names_in_expr, self).has_ops
    }

    /// `localNames`.
    ///
    /// The two `ExprKind`s are structurally identical; see the deviation note
    /// on [`crate::concrete::operators::ExprKind`], which is a duplicate of
    /// [`crate::common::ExprKind`] that should be deleted.  The match below is
    /// what that duplication costs.
    fn local_names(
        &self,
        names_in_expr: &BTreeSet<CQName>,
        kind: crate::concrete::operators::ExprKind,
        top: Option<&CQName>,
    ) -> (Vec<CQName>, Vec<NewNotation>) {
        let kind = match kind {
            crate::concrete::operators::ExprKind::IsExpr => ExprKind::IsExpr,
            crate::concrete::operators::ExprKind::IsPattern(d) => ExprKind::IsPattern(d),
        };
        local_names(kind, top, &get_operator_scope(names_in_expr, self))
    }

    /// `mapMaybe (isSimpleName <=< isUnqualified) (Map.keys globals) ++
    /// mapMaybe isSimpleName (AssocList.keys locals)` of `getOperatorScope`.
    fn simple_names_for_operators(&self, names_in_expr: &BTreeSet<CQName>) -> Vec<String> {
        let op = get_operator_scope(names_in_expr, self);
        op.scope
            .keys()
            .filter_map(|q| q.is_unqualified().and_then(|x| x.is_simple_name()))
            .chain(op.locals.iter().filter_map(|(x, _)| x.is_simple_name()))
            .map(|s| s.to_string())
            .collect()
    }

    /// `getDefinedNames`.
    fn defined_names(
        &self,
        names_in_expr: &BTreeSet<CQName>,
        kinds: &[KindOfName],
    ) -> Vec<List1<NewNotation>> {
        get_defined_names(
            &KindsOfNames::some(kinds.iter().copied()),
            &get_operator_scope(names_in_expr, self),
        )
    }
}

/// A [`ScopeInfo`] with the [`OperatorScope`] of one name set computed:
/// `opScope` of `buildParsers`, shared by `osHasOps`, `localNames` and
/// `getDefinedNames` as upstream shares it.  Asked about any other name set,
/// it computes that one, as the scope itself would.
struct PreparedOperatorScope<'s> {
    scope: &'s ScopeInfo,
    names: BTreeSet<CQName>,
    op: OperatorScope,
}

impl PreparedOperatorScope<'_> {
    fn with_op<R>(&self, names_in_expr: &BTreeSet<CQName>, f: impl FnOnce(&OperatorScope) -> R) -> R {
        if *names_in_expr == self.names {
            f(&self.op)
        } else {
            f(&get_operator_scope(names_in_expr, self.scope))
        }
    }
}

impl crate::concrete::operators::NotationsInScope for PreparedOperatorScope<'_> {
    fn has_operators(&self, names_in_expr: &BTreeSet<CQName>) -> bool {
        self.with_op(names_in_expr, |op| op.has_ops)
    }

    fn local_names(
        &self,
        names_in_expr: &BTreeSet<CQName>,
        kind: crate::concrete::operators::ExprKind,
        top: Option<&CQName>,
    ) -> (Vec<CQName>, Vec<NewNotation>) {
        let kind = match kind {
            crate::concrete::operators::ExprKind::IsExpr => ExprKind::IsExpr,
            crate::concrete::operators::ExprKind::IsPattern(d) => ExprKind::IsPattern(d),
        };
        self.with_op(names_in_expr, |op| local_names(kind, top, op))
    }

    fn simple_names_for_operators(&self, names_in_expr: &BTreeSet<CQName>) -> Vec<String> {
        self.scope.simple_names_for_operators(names_in_expr)
    }

    fn defined_names(
        &self,
        names_in_expr: &BTreeSet<CQName>,
        kinds: &[KindOfName],
    ) -> Vec<List1<NewNotation>> {
        self.with_op(names_in_expr, |op| {
            get_defined_names(&KindsOfNames::some(kinds.iter().copied()), op)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::base::{NameSpaceId, Scope};
    use super::*;
    use crate::abstract_syntax::name::{ModuleName, NameId, NameMetadata, QName, WhyInScope};
    use crate::concrete::name::{simple_binary_operator, simple_name};
    use crate::fixity::Fixity_;
    use crate::position::Range;
    use crate::top_level_module_name::boot::ModuleNameHash;
    use agda_utils::intern;
    use crate::scope::pmap::PMap as OrdMap;

    fn aname(s: &str) -> Name {
        Name::make(
            NameId(intern(s).index() as u64 + 1, ModuleNameHash::NONE),
            simple_name(s),
            Range::None,
            Fixity_::NONE,
            false,
        )
    }

    fn mname(ms: &[&str]) -> ModuleName {
        ModuleName::from_list(ms.iter().map(|m| aname(m)).collect())
    }

    fn abs(s: &str, concrete: CName, kind: KindOfName) -> AbstractName {
        let mut n = aname(s);
        n.concrete = concrete.clone();
        n.canonical = concrete;
        AbstractName {
            name: QName::new(mname(&["M"]), n),
            kind,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::none(),
        }
    }

    /// A `ScopeInfo` for module `M` holding `_+_` and `f`.
    fn info() -> ScopeInfo {
        let plus = simple_binary_operator("+");
        let mut s = Scope::empty();
        s.name = mname(&["M"]);
        s = s.add_name_to_scope(
            NameSpaceId::PublicNS,
            plus.clone(),
            abs("+", plus, KindOfName::FunName),
        );
        s = s.add_name_to_scope(
            NameSpaceId::PublicNS,
            simple_name("f"),
            abs("f", simple_name("f"), KindOfName::FunName),
        );
        s = s.add_name_to_scope(
            NameSpaceId::PublicNS,
            simple_name("c"),
            abs("c", simple_name("c"), KindOfName::ConName),
        );
        let mut info = ScopeInfo::empty();
        info.current = mname(&["M"]);
        info.modules = OrdMap::unit(mname(&["M"]), s);
        info.recompute_inverse_scope()
    }

    #[test]
    fn an_operator_part_pulls_in_the_operator() {
        // Parsing `x + y`: the raw expression mentions `+`, which is a *part*
        // of the operator `_+_`, so `_+_` must be in the operator scope.
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("+")));
        let os = get_operator_scope(&names, &info());
        assert!(os.has_ops);
        assert!(os.scope.keys().any(|q| q.to_string() == "_+_"));
    }

    #[test]
    fn a_plain_name_does_not_make_the_scope_an_operator_scope() {
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("f")));
        let os = get_operator_scope(&names, &info());
        assert!(!os.has_ops);
        assert_eq!(os.scope.len(), 1);
        assert!(os.scope.contains_key(&CQName::QName(simple_name("f"))));
    }

    #[test]
    fn a_name_that_is_not_in_scope_contributes_nothing() {
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("nope")));
        let os = get_operator_scope(&names, &info());
        assert!(os.is_null());
    }

    #[test]
    fn defined_names_can_be_filtered_by_kind() {
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("f")));
        names.insert(CQName::QName(simple_name("c")));
        let os = get_operator_scope(&names, &info());
        let cons = get_defined_names(&KindsOfNames::some([KindOfName::ConName]), &os);
        assert_eq!(cons.len(), 1);
        assert_eq!(cons[0].head().name.to_string(), "c");
        assert_eq!(get_defined_names(&KindsOfNames::all(), &os).len(), 2);
    }

    #[test]
    fn a_pattern_only_sees_constructor_like_names() {
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("f")));
        names.insert(CQName::QName(simple_name("c")));
        let os = get_operator_scope(&names, &info());

        let (xs, _) = local_names(ExprKind::IsPattern(DisplayLHS::NoDisplayLHS), None, &os);
        assert_eq!(
            xs.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
            vec!["c"]
        );

        // In an expression, and in a DISPLAY pragma, everything is visible.
        let (xs, _) = local_names(ExprKind::IsExpr, None, &os);
        assert_eq!(xs.len(), 2);
        let (xs, _) = local_names(ExprKind::IsPattern(DisplayLHS::YesDisplayLHS), None, &os);
        assert_eq!(xs.len(), 2);

        // ... and the name being defined is kept in even in a pattern.
        let top = CQName::QName(simple_name("f"));
        let (xs, _) = local_names(
            ExprKind::IsPattern(DisplayLHS::NoDisplayLHS),
            Some(&top),
            &os,
        );
        assert_eq!(xs.len(), 2);
    }

    #[test]
    fn only_names_with_a_notation_are_returned_as_notations() {
        let mut names = BTreeSet::new();
        names.insert(CQName::QName(simple_name("+")));
        names.insert(CQName::QName(simple_name("f")));
        let os = get_operator_scope(&names, &info());
        let (xs, nots) = local_names(ExprKind::IsExpr, None, &os);
        assert!(xs.len() >= 2);
        // `_+_` has a notation (derived from its name); `f` does not.
        assert_eq!(nots.len(), 1);
        assert_eq!(nots[0].name.to_string(), "_+_");
    }
}
