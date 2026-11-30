//! Mirrors `Agda.Syntax.Concrete.Fixity`: collecting fixity declarations (and
//! polarity pragmas) for concrete declarations.
//!
//! A fixity or `syntax` declaration is *not* attached to the name it talks
//! about; it is a declaration of its own, which has to appear in the same
//! block as the declaration it applies to (possibly outside an `abstract` or
//! `mutual` block).  [`fixities_and_polarities`] walks one block, gathers all
//! of them into a map, and reports the ways that can go wrong:
//!
//! * two declarations giving a fixity, or two giving a notation, for the same
//!   name (an error — but an `infix` and a `syntax` for the same name merge);
//! * a fixity declaration for a name the block does not declare (a warning, and
//!   the entry is dropped);
//! * a public mixfix name with no fixity declaration (a warning);
//! * two `POLARITY` pragmas for the same name (an error), an empty one (a
//!   warning), or one for something that is not a postulate (a warning).
//!
//! # Deviation from the Haskell original
//!
//! * `MonadFixityError` is an mtl-style class whose `throw*` members return
//!   `m a`.  Here [`MonadFixityError`] has an associated `Error` type and the
//!   `throw*` members *build* an error which the caller returns in an `Err`;
//!   the warnings stay as `()`-returning methods.  [`FixityCollector`] is a
//!   ready-made implementation that accumulates warnings in a `Vec`, which is
//!   what the tests use and what a caller with no monad of its own wants.
//! * The `MonadicFixPol` newtype exists only to give `m (Fixities,
//!   Polarities)` a `Semigroup` instance so that `foldMap` can be used.  We
//!   fold explicitly, right-nested, which is what `foldMap` over a list does;
//!   the nesting is observable, because it decides *which* conflicting pair is
//!   reported first.
//! * `Agda.Utils.Tuple.Pair` is not ported; a pair of conflicting fixities is
//!   `[Fixity_; 2]`.
//! * `Data.Map`/`Data.Set` become `BTreeMap`/`BTreeSet`, so that the order in
//!   which conflicts and unknown names are reported is the same deterministic
//!   `Ord`-order as upstream's.  A hash map would make the golden test output
//!   order-dependent on the hasher.

use crate::builtin::BuiltinId;
use crate::concrete::name::Name;
use crate::concrete::{
    remove_paren_p, Declaration, LHS, Occurrence, Pattern, PolarityPragma, Pragma, QName,
    RecordDirective, Set1,
};
use crate::fixity::{Fixity, Fixity_};
use crate::notation::{no_notation, Notation};
use crate::position::{HasRange, Range};
use agda_utils::List1;
use std::collections::{BTreeMap, BTreeSet};

/// The fixity (and notation) declared for each name in a block.
pub type Fixities = BTreeMap<Name, Fixity_>;

/// The polarities declared by `POLARITY` pragmas in a block.
///
/// `PragmaPolarities` upstream, defined in
/// `Agda.TypeChecking.Positivity.Occurrence`; the payload is a non-empty list
/// of occurrences, one per argument.
pub type PragmaPolarities = List1<crate::common::Ranged<Occurrence>>;

/// The polarity pragmas in a block.
pub type Polarities = BTreeMap<Name, PragmaPolarities>;

/* -------------------------------------------------------------------------- */
/* Errors and warnings                                                        */
/* -------------------------------------------------------------------------- */

/// How the caller reports the problems found while collecting fixities.
///
/// Mirrors the `MonadFixityError` class.  Upstream's implementations are the
/// scope monad (which turns these into real `TypeError`s and `Warning`s) and
/// the pure `Nice` monad of `Agda.Syntax.Concrete.Definitions`.
pub trait MonadFixityError {
    /// The type of a fatal fixity error.
    type Error;

    /// Two declarations give a fixity — or two give a notation — for the same
    /// name.  The pair is `[from the left map, from the right map]`.
    fn throw_multiple_fixity_decls(&mut self, ds: List1<(Name, [Fixity_; 2])>) -> Self::Error;

    /// Two `POLARITY` pragmas for the same name.
    fn throw_multiple_polarity_pragmas(&mut self, xs: List1<Name>) -> Self::Error;

    /// A fixity declaration for a name that the block does not declare.
    fn warn_unknown_names_in_fixity_decl(&mut self, xs: Set1<Name>);

    /// A `POLARITY` pragma for a name that the block does not declare.
    fn warn_unknown_names_in_polarity_pragmas(&mut self, xs: Set1<Name>);

    /// A public mixfix name with no fixity declaration.
    fn warn_unknown_fixity_in_mixfix_decl(&mut self, xs: Set1<Name>);

    /// A `POLARITY` pragma for something that is not a postulate.
    fn warn_polarity_pragmas_but_not_postulates(&mut self, xs: Set1<Name>);

    /// A `POLARITY` pragma with no occurrences.
    fn warn_empty_polarity_pragma(&mut self, r: Range);
}

/// The errors [`MonadFixityError`] can raise, as data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixityError {
    /// `MultipleFixityDecls`.
    MultipleFixityDecls(List1<(Name, [Fixity_; 2])>),
    /// `MultiplePolarityPragmas`.
    MultiplePolarityPragmas(List1<Name>),
}

/// The warnings [`MonadFixityError`] can emit, as data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixityWarning {
    /// `UnknownNamesInFixityDecl`.
    UnknownNamesInFixityDecl(Set1<Name>),
    /// `UnknownNamesInPolarityPragmas`.
    UnknownNamesInPolarityPragmas(Set1<Name>),
    /// `UnknownFixityInMixfixDecl`.
    UnknownFixityInMixfixDecl(Set1<Name>),
    /// `PolarityPragmasButNotPostulates`.
    PolarityPragmasButNotPostulates(Set1<Name>),
    /// `EmptyPolarityPragma`.
    EmptyPolarityPragma(Range),
}

/// A [`MonadFixityError`] that just records what happened.
#[derive(Clone, Debug, Default)]
pub struct FixityCollector {
    /// The warnings emitted, in order.
    pub warnings: Vec<FixityWarning>,
}

impl MonadFixityError for FixityCollector {
    type Error = FixityError;

    fn throw_multiple_fixity_decls(&mut self, ds: List1<(Name, [Fixity_; 2])>) -> FixityError {
        FixityError::MultipleFixityDecls(ds)
    }
    fn throw_multiple_polarity_pragmas(&mut self, xs: List1<Name>) -> FixityError {
        FixityError::MultiplePolarityPragmas(xs)
    }
    fn warn_unknown_names_in_fixity_decl(&mut self, xs: Set1<Name>) {
        self.warnings
            .push(FixityWarning::UnknownNamesInFixityDecl(xs));
    }
    fn warn_unknown_names_in_polarity_pragmas(&mut self, xs: Set1<Name>) {
        self.warnings
            .push(FixityWarning::UnknownNamesInPolarityPragmas(xs));
    }
    fn warn_unknown_fixity_in_mixfix_decl(&mut self, xs: Set1<Name>) {
        self.warnings
            .push(FixityWarning::UnknownFixityInMixfixDecl(xs));
    }
    fn warn_polarity_pragmas_but_not_postulates(&mut self, xs: Set1<Name>) {
        self.warnings
            .push(FixityWarning::PolarityPragmasButNotPostulates(xs));
    }
    fn warn_empty_polarity_pragma(&mut self, r: Range) {
        self.warnings.push(FixityWarning::EmptyPolarityPragma(r));
    }
}

/// Should warnings be emitted at all?
///
/// The same block is visited more than once (once while making the
/// declarations "nice", once while scope checking), and only the first visit
/// should warn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DoWarn {
    NoWarn,
    DoWarn,
}

/* -------------------------------------------------------------------------- */
/* Merging fixity maps                                                        */
/* -------------------------------------------------------------------------- */

/// Two fixity declarations for one name are compatible when at most one of
/// them gives a fixity and at most one gives a notation.
fn compatible(a: &Fixity_, b: &Fixity_) -> bool {
    (a.fixity.is_null() || b.fixity.is_null())
        && (a.notation.is_empty() || b.notation.is_empty())
}

/// Merge two compatible fixity declarations for the same name.
///
/// Panics if they are not compatible; [`plus_fixities`] checks first, exactly
/// as upstream's `__IMPOSSIBLE__` documents.
fn merge_fixities(a: Fixity_, b: Fixity_) -> Fixity_ {
    let range = a.fixity.range.fuse(&b.fixity.range);
    let fixity = if a.fixity.is_null() {
        b.fixity
    } else if b.fixity.is_null() {
        a.fixity
    } else {
        unreachable!("mergeFixities on incompatible fixities")
    };
    let notation: Notation = if a.notation.is_empty() {
        b.notation
    } else if b.notation.is_empty() {
        a.notation
    } else {
        unreachable!("mergeFixities on incompatible notations")
    };
    // Upstream: @Fixity' f s $ fuseRange r1 r2@, where @r1@/@r2@ are the
    // *name* ranges; the merged fixity keeps its own range.
    Fixity_ {
        fixity: Fixity { range, ..fixity },
        notation,
        name_range: a.name_range.fuse(&b.name_range),
    }
}

/// Disjoint union of two fixity maps; fails if they are not disjoint.
///
/// `plusFixities`.
pub fn plus_fixities<M: MonadFixityError>(
    m: &mut M,
    m1: Fixities,
    m2: Fixities,
) -> Result<Fixities, M::Error> {
    let conflicts: Vec<(Name, [Fixity_; 2])> = m1
        .iter()
        .filter_map(|(x, f1)| {
            let f2 = m2.get(x)?;
            (!compatible(f1, f2)).then(|| (x.clone(), [f1.clone(), f2.clone()]))
        })
        .collect();
    if let Some(ds) = List1::from_vec(conflicts) {
        return Err(m.throw_multiple_fixity_decls(ds));
    }
    let mut out = m1;
    for (x, f2) in m2 {
        match out.remove(&x) {
            None => {
                out.insert(x, f2);
            }
            Some(f1) => {
                out.insert(x, merge_fixities(f1, f2));
            }
        }
    }
    Ok(out)
}

/// Disjoint union of two polarity maps; fails if they are not disjoint.
fn merge_polarities<M: MonadFixityError>(
    m: &mut M,
    p1: Polarities,
    p2: Polarities,
) -> Result<Polarities, M::Error> {
    let clash: Vec<Name> = p1
        .keys()
        .filter(|x| p2.contains_key(*x))
        .cloned()
        .collect();
    if let Some(ks) = List1::from_vec(clash) {
        return Err(m.throw_multiple_polarity_pragmas(ks));
    }
    let mut out = p1;
    out.extend(p2);
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Collecting                                                                 */
/* -------------------------------------------------------------------------- */

/// Get the fixities and polarity pragmas from the current block.
///
/// Does not go inside modules and `where` blocks: those declarations have to
/// appear at the same level (or possibly outside an `abstract` or `mutual`
/// block) as their target declaration.
///
/// `fixitiesAndPolarities`.
pub fn fixities_and_polarities<M: MonadFixityError>(
    m: &mut M,
    do_warn: DoWarn,
    ds: &[Declaration],
) -> Result<(Fixities, Polarities), M::Error> {
    let (mut fixs, mut pols) = fixities_and_polarities_(m, ds)?;

    let mut names = DeclaredNames::default();
    for d in ds {
        names.union(declared_names(d));
    }
    let DeclaredNames {
        all_names: declared,
        postulates,
        private_names,
    } = names;
    let public_names: BTreeSet<Name> = declared.difference(&private_names).cloned().collect();

    // If we have names in fixity declarations which are not defined in the
    // appropriate scope, raise a warning and delete them from fixs.
    if let Some(unknown) = set1(fixs.keys().filter(|k| !declared.contains(*k)).cloned()) {
        if do_warn == DoWarn::DoWarn {
            m.warn_unknown_names_in_fixity_decl(unknown);
        }
        fixs.retain(|k, _| declared.contains(k));
    }

    // Same for undefined names in polarity declarations.
    if let Some(unknown) = set1(pols.keys().filter(|k| !declared.contains(*k)).cloned()) {
        if do_warn == DoWarn::DoWarn {
            m.warn_unknown_names_in_polarity_pragmas(unknown);
        }
        pols.retain(|k, _| declared.contains(k));
    }

    // If we have public mixfix identifiers without a corresponding fixity
    // declaration, we raise a warning.
    if let Some(xs) = set1(
        public_names
            .iter()
            .filter(|x| x.is_open_mixfix() && !fixs.contains_key(*x))
            .cloned(),
    ) {
        if do_warn == DoWarn::DoWarn {
            m.warn_unknown_fixity_in_mixfix_decl(xs);
        }
    }

    // Check that every polarity pragma is used for a postulate.
    if let Some(xs) = set1(pols.keys().filter(|k| !postulates.contains(*k)).cloned()) {
        if do_warn == DoWarn::DoWarn {
            m.warn_polarity_pragmas_but_not_postulates(xs);
        }
    }

    Ok((fixs, pols))
}

/// A non-empty set, or nothing.  `Set1.ifNull` / `Set1.unlessNull`.
fn set1(xs: impl Iterator<Item = Name>) -> Option<Set1<Name>> {
    List1::from_vec(xs.collect())
}

/// `fixitiesAndPolarities'`: the raw collection, before any checking.
///
/// The fold is right-nested, matching `foldMap` over a list, because the
/// nesting decides which conflicting pair is reported.
fn fixities_and_polarities_<M: MonadFixityError>(
    m: &mut M,
    ds: &[Declaration],
) -> Result<(Fixities, Polarities), M::Error> {
    let Some((d, rest)) = ds.split_first() else {
        return Ok((Fixities::new(), Polarities::new()));
    };
    let (f1, p1) = one_declaration(m, d)?;
    let (f2, p2) = fixities_and_polarities_(m, rest)?;
    let f = plus_fixities(m, f1, f2)?;
    let p = merge_polarities(m, p1, p2)?;
    Ok((f, p))
}

/// The fixities and polarities declared by a single declaration.
fn one_declaration<M: MonadFixityError>(
    m: &mut M,
    d: &Declaration,
) -> Result<(Fixities, Polarities), M::Error> {
    let empty = || (Fixities::new(), Polarities::new());
    match d {
        // These declarations define polarities:
        Declaration::Pragma(p) => match &**p {
            Pragma::PolarityPragma(r, b) => {
                let PolarityPragma { name, occurrences } = &**b;
                match List1::from_vec(occurrences.to_vec()) {
                    None => {
                        m.warn_empty_polarity_pragma(r.clone());
                        Ok(empty())
                    }
                    Some(occs) => {
                        let mut pols = Polarities::new();
                        pols.insert(name.clone(), occs);
                        Ok((Fixities::new(), pols))
                    }
                }
            }
            _ => Ok(empty()),
        },

        // These declarations define fixities:
        Declaration::Syntax(s) => {
            let mut fixs = Fixities::new();
            fixs.insert(
                s.name.clone(),
                Fixity_::new(Fixity::NONE, s.notation.clone(), s.name.range()),
            );
            Ok((fixs, Polarities::new()))
        }
        Declaration::Infix(i) => {
            // Andreas, 2025-07-25, issue #5224: warn when `names` contains
            // duplicates.  That is achieved through `plus_fixities`, so the
            // singletons must be merged one at a time and right-nested.
            let mut acc = empty();
            for x in i.names.iter().rev() {
                let mut fixs = Fixities::new();
                fixs.insert(
                    x.clone(),
                    Fixity_::new(i.fixity.clone(), no_notation(), x.range()),
                );
                let f = plus_fixities(m, fixs, acc.0)?;
                acc = (f, acc.1);
            }
            Ok(acc)
        }

        // We look into these blocks:
        Declaration::Mutual(_, ds)
        | Declaration::InterleavedMutual(_, ds)
        | Declaration::Abstract(_, ds)
        | Declaration::Private(_, _, ds)
        | Declaration::InstanceB(_, ds)
        | Declaration::Macro(_, ds)
        | Declaration::Opaque(_, ds) => fixities_and_polarities_(m, ds),

        // All other declarations are ignored.  Upstream expands these boring
        // cases one by one to trigger a revisit if `Declaration` grows a
        // constructor; the same job is done here by the exhaustiveness check,
        // which fires on a new variant.
        Declaration::TypeSig(_)
        | Declaration::FieldSig(_)
        | Declaration::Generalize(_, _)
        | Declaration::Field(_, _)
        | Declaration::FunClause(_)
        | Declaration::DataSig(_, _)
        | Declaration::DataDef(_, _)
        | Declaration::Data(_, _)
        | Declaration::RecordSig(_, _)
        | Declaration::RecordDef(_, _)
        | Declaration::Record(_, _)
        | Declaration::LoneConstructor(_, _)
        | Declaration::PatternSyn(_, _)
        | Declaration::Postulate(_, _)
        | Declaration::Primitive(_, _)
        | Declaration::Open(_, _)
        | Declaration::Import(_)
        | Declaration::ModuleMacro(_, _)
        | Declaration::Module(_, _)
        | Declaration::UnquoteDecl(_, _)
        | Declaration::UnquoteDef(_, _)
        | Declaration::UnquoteData(_, _)
        | Declaration::Unfolding(_, _) => Ok(empty()),
    }
}

/* -------------------------------------------------------------------------- */
/* Which names a block declares                                               */
/* -------------------------------------------------------------------------- */

/// The names declared by a block, split into the ones a polarity pragma may
/// talk about and the ones a mixfix warning may talk about.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclaredNames {
    /// `_allNames`.
    pub all_names: BTreeSet<Name>,
    /// `_postulates`.
    pub postulates: BTreeSet<Name>,
    /// `_privateNames`.
    pub private_names: BTreeSet<Name>,
}

impl DeclaredNames {
    /// The `Semigroup` instance, in place.
    fn union(&mut self, other: DeclaredNames) {
        self.all_names.extend(other.all_names);
        self.postulates.extend(other.postulates);
        self.private_names.extend(other.private_names);
    }

    /// `allPostulates`.
    fn all_postulates(mut self) -> DeclaredNames {
        self.postulates.extend(self.all_names.iter().cloned());
        self
    }

    /// `allPrivateNames`.
    fn all_private_names(mut self) -> DeclaredNames {
        self.private_names.extend(self.all_names.iter().cloned());
        self
    }

    /// `declaresNames`.
    fn names(xs: impl IntoIterator<Item = Name>) -> DeclaredNames {
        DeclaredNames {
            all_names: xs.into_iter().collect(),
            ..Default::default()
        }
    }

    /// `declaresName`.
    fn name(x: Name) -> DeclaredNames {
        DeclaredNames::names([x])
    }
}

/// The names defined in a declaration.  Stays in the current scope, i.e. does
/// not go into modules.
///
/// `declaredNames`.
pub fn declared_names(d: &Declaration) -> DeclaredNames {
    let all = |ds: &[Declaration]| {
        let mut acc = DeclaredNames::default();
        for d in ds {
            acc.union(declared_names(d));
        }
        acc
    };
    match d {
        Declaration::TypeSig(b) => DeclaredNames::name(b.name.clone()),
        Declaration::FieldSig(b) => DeclaredNames::name(b.name.clone()),
        Declaration::Field(_, fs) => all(fs),
        Declaration::FunClause(b) => match &b.lhs {
            LHS {
                original_pattern: p,
                rewrite_eqn,
                with_expr,
            } if rewrite_eqn.is_empty() && with_expr.is_empty() => {
                match remove_paren_p(p.clone()) {
                    Pattern::IdentP(_, q) => match *q {
                        QName::QName(x) => DeclaredNames::name(x),
                        QName::Qual(..) => DeclaredNames::default(),
                    },
                    _ => DeclaredNames::default(),
                }
            }
            _ => DeclaredNames::default(),
        },
        Declaration::DataSig(_, b) => DeclaredNames::name(b.name.clone()),
        Declaration::DataDef(_, b) => all(&b.constructors),
        Declaration::Data(_, b) => {
            let mut acc = DeclaredNames::name(b.name.clone());
            acc.union(all(&b.constructors));
            acc
        }
        Declaration::RecordSig(_, b) => DeclaredNames::name(b.name.clone()),
        Declaration::RecordDef(_, b) => {
            DeclaredNames::names(rec_dir_constructor(&b.directives))
        }
        Declaration::Record(_, b) => {
            let mut xs = vec![b.name.clone()];
            xs.extend(rec_dir_constructor(&b.directives));
            DeclaredNames::names(xs)
        }
        Declaration::Infix(_) | Declaration::Syntax(_) => DeclaredNames::default(),
        Declaration::PatternSyn(_, b) => DeclaredNames::name(b.name.clone()),
        Declaration::Mutual(_, ds)
        | Declaration::InterleavedMutual(_, ds)
        | Declaration::LoneConstructor(_, ds)
        | Declaration::Abstract(_, ds)
        | Declaration::InstanceB(_, ds)
        | Declaration::Macro(_, ds)
        | Declaration::Primitive(_, ds)
        | Declaration::Generalize(_, ds)
        | Declaration::Opaque(_, ds) => all(ds),
        Declaration::Private(_, _, ds) => all(ds).all_private_names(),
        Declaration::Postulate(_, ds) => all(ds).all_postulates(),
        Declaration::Open(_, _)
        | Declaration::Unfolding(_, _)
        | Declaration::Import(_)
        | Declaration::ModuleMacro(_, _)
        | Declaration::Module(_, _)
        | Declaration::UnquoteDef(_, _) => DeclaredNames::default(),
        Declaration::UnquoteDecl(_, b) => DeclaredNames::names(b.names.to_vec()),
        Declaration::UnquoteData(_, b) => {
            let mut xs = vec![b.name.clone()];
            xs.extend(b.constructors.iter().cloned());
            DeclaredNames::names(xs)
        }
        // `BUILTIN` pragmas which do not require an accompanying definition
        // declare the (unqualified) name they mention.
        Declaration::Pragma(p) => match &**p {
            Pragma::BuiltinPragma(_, b, q) => match (BuiltinId::by_id(b.thing.as_str()), &**q) {
                (Some(id), QName::QName(x)) if id.is_builtin_no_def() => {
                    DeclaredNames::name(x.clone())
                }
                _ => DeclaredNames::default(),
            },
            _ => DeclaredNames::default(),
        },
    }
}

/// The constructor named by a `record`'s directives, if any.
///
/// `recDirConstructor`.
fn rec_dir_constructor(ds: &[RecordDirective]) -> Option<Name> {
    ds.iter().find_map(|d| match d {
        RecordDirective::Constructor(x, _) => Some(x.clone()),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{default_arg_info, KwRange, Origin, Ranged};
    use crate::concrete::name::{string_name_parts, NameInScope};
    use crate::concrete::{Expr, Infix, Syntax, TacticAttribute, TypeSig};
    use crate::fixity::{Associativity, FixityLevel};
    use crate::notation::{syntax_of, NotationPart};

    fn cname(s: &str) -> Name {
        Name::Name {
            range: Range::None,
            in_scope: NameInScope::InScope,
            parts: string_name_parts(s),
        }
    }

    fn fixity(level: f64, assoc: Associativity) -> Fixity {
        Fixity::new(Range::None, FixityLevel::related(level), assoc)
    }

    /// `infixl 40 x y ...`
    fn infix_decl(f: Fixity, names: &[&str]) -> Declaration {
        Declaration::Infix(Box::new(Infix {
            fixity: f,
            names: List1::from_vec(names.iter().map(|s| cname(s)).collect()).expect("non-empty"),
        }))
    }

    /// `syntax x = ...`
    fn syntax_decl(name: &str, notation_of: &str) -> Declaration {
        Declaration::Syntax(Box::new(Syntax {
            name: cname(name),
            notation: syntax_of(&cname(notation_of)),
        }))
    }

    /// `x : _`
    fn type_sig(name: &str) -> Declaration {
        Declaration::TypeSig(Box::new(TypeSig {
            info: default_arg_info(),
            tactic: TacticAttribute::default(),
            name: cname(name),
            ty: Expr::Underscore(Range::None, None),
        }))
    }

    fn polarity(name: &str, occs: &[Occurrence]) -> Declaration {
        Declaration::Pragma(Box::new(Pragma::PolarityPragma(
            Range::None,
            Box::new(PolarityPragma {
                name: cname(name),
                occurrences: occs
                    .iter()
                    .map(|o| Ranged::new(Range::None, *o))
                    .collect(),
            }),
        )))
    }

    fn collect(ds: &[Declaration]) -> (Result<(Fixities, Polarities), FixityError>, Vec<FixityWarning>) {
        let mut m = FixityCollector::default();
        let r = fixities_and_polarities(&mut m, DoWarn::DoWarn, ds);
        (r, m.warnings)
    }

    /* ---- merging ---- */

    /// An `infix` and a `syntax` declaration for the same name merge: the
    /// fixity applies to the notation.  Observed from `agda 2.9.0`.
    #[test]
    fn a_fixity_and_a_notation_for_one_name_merge() {
        let ds = [
            type_sig("F"),
            infix_decl(fixity(5.0, Associativity::LeftAssoc), &["F"]),
            syntax_decl("F", "_x_"),
        ];
        let (r, ws) = collect(&ds);
        let (fixs, _) = r.expect("no conflict");
        assert!(ws.is_empty(), "{ws:?}");
        let f = &fixs[&cname("F")];
        assert_eq!(f.fixity.level, FixityLevel::related(5.0));
        assert_eq!(f.fixity.assoc, Associativity::LeftAssoc);
        assert_eq!(f.notation.len(), syntax_of(&cname("_x_")).len());
    }

    /// Two fixity declarations for one name are an error.
    /// Cf. Agda's `test/Fail/MultipleFixityDecl.agda`.
    #[test]
    fn two_fixity_declarations_for_one_name_conflict() {
        let ds = [
            type_sig("_+_"),
            infix_decl(fixity(40.0, Associativity::LeftAssoc), &["_+_"]),
            infix_decl(fixity(60.0, Associativity::RightAssoc), &["_+_"]),
        ];
        let (r, _) = collect(&ds);
        match r {
            Err(FixityError::MultipleFixityDecls(ds)) => {
                assert_eq!(ds.len(), 1);
                let (x, [a, b]) = &ds.head();
                assert_eq!(x, &cname("_+_"));
                assert_eq!(a.fixity.level, FixityLevel::related(40.0));
                assert_eq!(b.fixity.level, FixityLevel::related(60.0));
            }
            other => panic!("expected a conflict, got {other:?}"),
        }
    }

    /// Two `syntax` declarations for one name are an error too.
    /// Cf. Agda's `test/Fail/MultipleNotations.agda`.
    #[test]
    fn two_notations_for_one_name_conflict() {
        let ds = [type_sig("c"), syntax_decl("c", "[[_]]"), syntax_decl("c", "_+_")];
        let (r, _) = collect(&ds);
        assert!(matches!(r, Err(FixityError::MultipleFixityDecls(_))));
    }

    /// Agda issue #5224: a name repeated *within* one `infix` declaration is
    /// caught by the same mechanism.  Cf. `test/Fail/Issue5524.agda`.
    #[test]
    fn a_name_repeated_in_one_fixity_declaration_conflicts() {
        let ds = [
            type_sig("_&_"),
            infix_decl(fixity(1.0, Associativity::NonAssoc), &["_&_", "_&_"]),
        ];
        let (r, _) = collect(&ds);
        assert!(matches!(r, Err(FixityError::MultipleFixityDecls(_))));
    }

    /* ---- unknown names ---- */

    /// A fixity declaration for a name the block does not declare is reported,
    /// and the entry is dropped.  Cf. `test/Fail/UnknownNameInFixityDecl.agda`.
    #[test]
    fn a_fixity_for_an_unknown_name_is_reported_and_dropped() {
        let ds = [infix_decl(fixity(40.0, Associativity::LeftAssoc), &["_nosuch_"])];
        let (r, ws) = collect(&ds);
        let (fixs, _) = r.expect("not an error here");
        assert!(fixs.is_empty());
        assert_eq!(
            ws,
            vec![FixityWarning::UnknownNamesInFixityDecl(List1::singleton(
                cname("_nosuch_")
            ))]
        );
    }

    /// A public mixfix name with no fixity declaration warns.
    #[test]
    fn a_mixfix_name_without_a_fixity_declaration_warns() {
        let ds = [type_sig("_+_")];
        let (r, ws) = collect(&ds);
        r.expect("not an error");
        assert_eq!(
            ws,
            vec![FixityWarning::UnknownFixityInMixfixDecl(List1::singleton(
                cname("_+_")
            ))]
        );
    }

    /// ... but not when it is private, and not when it has one.
    #[test]
    fn a_private_or_declared_mixfix_name_does_not_warn() {
        let ds = [
            Declaration::Private(
                KwRange::default(),
                Origin::UserWritten,
                Box::new([type_sig("_*_")]),
            ),
            type_sig("_+_"),
            infix_decl(fixity(40.0, Associativity::LeftAssoc), &["_+_"]),
        ];
        let (r, ws) = collect(&ds);
        r.expect("not an error");
        assert!(ws.is_empty(), "{ws:?}");
    }

    /// A plain name never warns, mixfix or not.
    #[test]
    fn a_plain_name_does_not_warn() {
        let (r, ws) = collect(&[type_sig("f")]);
        r.expect("not an error");
        assert!(ws.is_empty(), "{ws:?}");
    }

    /* ---- where declarations are looked for ---- */

    /// The collector descends into `mutual`, `abstract`, `private`,
    /// `instance`, `macro` and `opaque` blocks, but not into modules.
    #[test]
    fn nested_blocks_are_looked_into() {
        let inner = [
            type_sig("_+_"),
            infix_decl(fixity(40.0, Associativity::LeftAssoc), &["_+_"]),
        ];
        for wrap in [
            Declaration::Mutual(KwRange::default(), Box::new(inner.clone())),
            Declaration::Abstract(KwRange::default(), Box::new(inner.clone())),
            Declaration::InstanceB(KwRange::default(), Box::new(inner.clone())),
            Declaration::Macro(KwRange::default(), Box::new(inner.clone())),
            Declaration::Opaque(KwRange::default(), Box::new(inner.clone())),
        ] {
            let (r, ws) = collect(std::slice::from_ref(&wrap));
            let (fixs, _) = r.expect("no conflict");
            assert_eq!(fixs.len(), 1, "{wrap:?}");
            assert!(ws.is_empty(), "{ws:?}");
        }
    }

    /* ---- polarity pragmas ---- */

    #[test]
    fn an_empty_polarity_pragma_warns() {
        let ds = [type_sig("f"), polarity("f", &[])];
        let (r, ws) = collect(&ds);
        let (_, pols) = r.expect("not an error");
        assert!(pols.is_empty());
        assert!(
            ws.contains(&FixityWarning::EmptyPolarityPragma(Range::None)),
            "{ws:?}"
        );
    }

    #[test]
    fn two_polarity_pragmas_for_one_name_conflict() {
        let ds = [
            Declaration::Postulate(KwRange::default(), Box::new([type_sig("f")])),
            polarity("f", &[Occurrence::StrictPos]),
            polarity("f", &[Occurrence::Mixed]),
        ];
        let (r, _) = collect(&ds);
        assert!(matches!(r, Err(FixityError::MultiplePolarityPragmas(_))));
    }

    /// A polarity pragma for something that is not a postulate warns.
    #[test]
    fn a_polarity_pragma_for_a_non_postulate_warns() {
        let ds = [type_sig("f"), polarity("f", &[Occurrence::StrictPos])];
        let (r, ws) = collect(&ds);
        r.expect("not an error");
        assert!(
            ws.contains(&FixityWarning::PolarityPragmasButNotPostulates(
                List1::singleton(cname("f"))
            )),
            "{ws:?}"
        );
    }

    #[test]
    fn a_polarity_pragma_for_a_postulate_is_fine() {
        let ds = [
            Declaration::Postulate(KwRange::default(), Box::new([type_sig("f")])),
            polarity("f", &[Occurrence::StrictPos]),
        ];
        let (r, ws) = collect(&ds);
        let (_, pols) = r.expect("not an error");
        assert_eq!(pols.len(), 1);
        assert!(ws.is_empty(), "{ws:?}");
    }

    /* ---- suppressing the warnings ---- */

    #[test]
    fn no_warn_suppresses_every_warning_but_no_error() {
        let ds = [infix_decl(fixity(40.0, Associativity::LeftAssoc), &["_nosuch_"])];
        let mut m = FixityCollector::default();
        let r = fixities_and_polarities(&mut m, DoWarn::NoWarn, &ds);
        assert!(r.expect("not an error").0.is_empty());
        assert!(m.warnings.is_empty());
    }

    /// Silences an unused-import warning.
    #[test]
    fn notation_parts_are_reachable() {
        assert!(syntax_of(&cname("_+_"))
            .iter()
            .any(|p| matches!(p, NotationPart::IdPart(_))));
    }
}
