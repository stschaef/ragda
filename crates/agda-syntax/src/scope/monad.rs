//! Mirrors `Agda.Syntax.Scope.Monad`: the stateful half of the scope checker.
//!
//! # Deviation from the Haskell original: where the state lives
//!
//! Upstream, `type ScopeM = TCM`.  Every function here is a `TCM` action that
//! reads and writes `stScope :: ScopeInfo`, draws fresh `NameId`s from
//! `stFreshNameId`, raises `TypeError`s and posts `Warning`s.
//!
//! That is *not* available to us, and must not be: `agda-tc` depends on
//! `agda-syntax`, so `agda-syntax` may not depend on `agda-tc`.  Making
//! `Scope.Monad` need the `TCM` would therefore either invert the module tree
//! or create a cycle.
//!
//! So the state is here, in [`ScopeM`], and it is exactly the state the scope
//! checker actually touches:
//!
//! | Haskell (`TCState`/`TCEnv` field) | here                          |
//! |-----------------------------------|-------------------------------|
//! | `stScope`                         | [`ScopeM::scope`]             |
//! | `stFreshNameId`                   | [`ScopeM::supply`]            |
//! | `stTCWarnings` (scope warnings)   | [`ScopeM::warnings`]          |
//! | `typeError`                       | `Err(`[`ScopeError`]`)`       |
//! | `stScope ^. scopePolarities`      | [`ScopeM::polarities`]        |
//! | `envAbstractMode`, `envMutualBlock`, … | [`ScopeEnv`]             |
//! | `pragmaOptions` (the few that matter) | [`ScopeOptions`]          |
//! | `stDecodedModules` / `stVisitedModules` | [`ImportResolver`]      |
//!
//! The last row is the *only* genuinely external service: to scope-check
//! `import M` we must know what `M` exports, and that means loading and
//! scope-checking another file, which is a driver concern.  It is therefore a
//! trait with a default do-nothing implementation ([`NoImports`]), which
//! `agda-driver` (or `agda-tc`) implements.  Nothing else in this module
//! reaches outside the crate.
//!
//! When the type checker wants to scope-check, it constructs a [`ScopeM`],
//! runs it, takes the resulting [`ScopeInfo`] and maps [`ScopeError`] into its
//! own `TypeError::ScopeError`.  That is the direction `agda-tc`'s
//! `a_scope_checker_can_use_the_monad` test already anticipates: a scope error
//! carries a concrete name and a range, and needs no interned `QNameId`.
//!
//! # What is ported
//!
//! | Haskell                        | here                                  |
//! |--------------------------------|---------------------------------------|
//! | `getCurrentScope`              | [`ScopeM::current_scope`]             |
//! | `getNamedScope`                | [`ScopeM::named_scope`]               |
//! | `createModule`                 | [`ScopeM::create_module`]             |
//! | `modifyCurrentScope`           | [`ScopeM::modify_current_scope`]      |
//! | `modifyNamedScope`             | [`ScopeM::modify_named_scope`]        |
//! | `withCurrentModule`            | [`ScopeM::with_current_module`]       |
//! | `getLocalVars`/`setLocalVars`  | [`ScopeM::local_vars`] / [`ScopeM::set_local_vars`] |
//! | `withLocalVars`                | [`ScopeM::with_local_vars`]           |
//! | `outsideLocalVars`             | [`ScopeM::outside_local_vars`]        |
//! | `checkNoShadowing`             | [`ScopeM::check_no_shadowing`]        |
//! | `getVarsToBind`/`addVarToBind` | [`ScopeM::vars_to_bind`] / [`ScopeM::add_var_to_bind`] |
//! | `bindVarsToBind`               | [`ScopeM::bind_vars_to_bind`]         |
//! | `annotateDecls`/`annotateExpr` | [`ScopeM::annotate_decls`] / [`ScopeM::annotate_expr`] |
//! | `freshAbstractName{,_}`        | [`ScopeM::fresh_abstract_name`], [`ScopeM::fresh_abstract_name_`] |
//! | `freshAbstractQName{,'}`       | [`ScopeM::fresh_abstract_qname`], [`ScopeM::fresh_abstract_qname_`] |
//! | `freshConcreteName`            | [`ScopeM::fresh_concrete_name`]       |
//! | `resolveName{,'}`              | [`ScopeM::resolve_name`], [`ScopeM::resolve_name_`] |
//! | `tryResolveName`               | [`ScopeM::try_resolve_name`]          |
//! | `resolveModule`                | [`ScopeM::resolve_module`]            |
//! | `getConcreteFixity`            | [`ScopeM::concrete_fixity`]           |
//! | `computeFixitiesAndPolarities` | [`ScopeM::compute_fixities_and_polarities`] |
//! | `getNotation`                  | [`ScopeM::notation`]                  |
//! | `bindVariable`, `unbindVariable`| [`ScopeM::bind_variable`], [`ScopeM::unbind_variable`] |
//! | `bindName{,',''}`              | [`ScopeM::bind_name`], [`ScopeM::bind_name_`], [`ScopeM::bind_name__`] |
//! | `rebindName`                   | [`ScopeM::rebind_name`]               |
//! | `bindModule`, `bindQModule`    | [`ScopeM::bind_module`], [`ScopeM::bind_qmodule`] |
//! | `applyImportDirectiveM`        | [`ScopeM::apply_import_directive_m`]  |
//! | `openModule{,_}`               | [`ScopeM::open_module`], [`ScopeM::open_module_`] |
//! | `isDatatypeModule`             | [`ScopeM::is_datatype_module`]        |
//! | `setContextPrecedence` etc.    | [`ScopeM::with_context_precedence`]   |
//!
//! Not ported in this pass, and each of them noted at its call site:
//! `copyScope` (module applications copy nothing yet — see
//! [`ScopeM::copy_scope`]), `bindRecordConstructorPseudoName` and
//! `dropRecordConstructorPseudoName` (so `R.constructor` does not resolve),
//! `canHaveSuffixTest` (which needs the builtin table, so `Set₁` resolves as a
//! plain name rather than a suffixed `Set`), and the generalisation
//! bookkeeping (`addGeneralizable`, `raiseWarningsOnUsage`).

use std::collections::{BTreeMap, BTreeSet};

use crate::abstract_syntax::name::{
    AbstractModule, AbstractName, KindOfName, ModuleName, Name, NameId, NameIdSupply, NameMetadata,
    QName, Suffix, WhyInScope,
};
use crate::common::{Access, ConstructorOrPatternSynonym, InteractionId, KwRange, Nat};
use crate::concrete::fixity::{fixities_and_polarities, DoWarn, MonadFixityError, Polarities};
use crate::concrete::name::{IsNoName, Name as CName, QName as CQName, Suffix as CSuffix};
use crate::concrete::{ImportDirective as CImportDirective, Set1};
use crate::fixity::{Fixity_, Precedence, PrecedenceStack};
use crate::notation::{merge_notations, names_to_notation, NewNotation};
use crate::position::{HasRange, KillRange, Range, SetRange};
use crate::scope::base::{
    local_name_space, merge_scope, AmbiguousNameReason, BindingSource, ImportDirectiveProblem,
    KindsOfNames, List2, LocalVar, LocalVars, ModulesInScope, NameMapEntry, NameSpace, NameSpaceId,
    NamesInScope, ResolvedName, Scope, ScopeInfo,
};
use crate::abstract_syntax::ScopeCopyInfo;
use crate::scope::base::UnusedImportsState;
use crate::top_level_module_name::boot::ModuleNameHash;
use agda_utils::List1;

/* -------------------------------------------------------------------------- */
/* Errors and warnings                                                        */
/* -------------------------------------------------------------------------- */

/// The scope checker's fatal errors.
///
/// These are the `TypeError` constructors that `Scope.Monad` and
/// `ConcreteToAbstract` throw.  They stay in `agda-syntax` — and so keep the
/// crate free of any dependency on `agda-tc` — because at scope-check time the
/// offending thing is *concrete*: a `C.Name` and a `Range`, with nothing
/// interned.  `agda-tc` maps this onto its `TypeError::ScopeError`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeError {
    /// `NotInScope`.
    NotInScope(CQName),
    /// `NoSuchModule`.
    NoSuchModule(CQName),
    /// `AmbiguousName`.
    AmbiguousName(CQName, Box<AmbiguousNameReason>),
    /// `AmbiguousModule`.
    AmbiguousModule(CQName, List1<ModuleName>),
    /// `ConstructorNameOfNonRecord`.
    ConstructorNameOfNonRecord(Box<ResolvedName>),
    /// `ClashingDefinition`.
    ClashingDefinition(CQName, Box<ClashingWith>),
    /// `ClashingModule`.
    ClashingModule(ModuleName, ModuleName),
    /// `ShadowedModule`.
    ShadowedModule(CName, List1<ModuleName>),
    /// `QualifiedLocalModule`.
    QualifiedLocalModule(Range),
    /// `MissingTypeSignature` for a function.
    MissingTypeSignature(Range),
    /// `DeclarationsAfterTopLevelModule`.
    DeclarationsAfterTopLevelModule(Range),
    /// `IllegalDeclarationBeforeTopLevelModule`.
    IllegalDeclarationBeforeTopLevelModule(Range),
    /// `IllegalLetInTelescope C.TypedBinding` (`Monad/Base.hs:5830`,
    /// `Errors/Names.hs:140`): a `let`/`open` binding in a `data` or `record`
    /// telescope.  Raised at `ensure_no_let_stms`' `TypedBinding::TLet` arm,
    /// which is upstream's `ConcreteToAbstract.hs:1415`
    /// (`tb@C.TLet{} -> typeError $ IllegalLetInTelescope tb`).
    ///
    /// Split from `IllegalPatternInTelescope` because upstream's `typeErrorName`
    /// has two constructors, not one: printing a single `IllegalBindingInTelescope`
    /// for both is a name Agda 2.9.0 cannot produce, so no golden could ever
    /// match it.  The `Range` is the binding's, as before.
    IllegalLetInTelescope(Range),
    /// `IllegalPatternInTelescope C.Binder` (`Monad/Base.hs:5831`,
    /// `Errors/Names.hs:141`): a pattern binder in a `data` or `record`
    /// telescope.  Raised at `ensure_no_let_stms`' `no_pattern` helper, which
    /// is upstream's `ConcreteToAbstract.hs:1411`
    /// (`when (isJust p) $ typeError $ IllegalPatternInTelescope arg`).
    IllegalPatternInTelescope(Range),
    /// `MultipleFixityDecls` / `MultiplePolarityPragmas`: raised by
    /// `computeFixitiesAndPolarities`.
    FixityError(Box<crate::concrete::fixity::FixityError>),
    /// `NicifierError`: the nicifier rejected the declaration block.
    NicifierError(Box<crate::concrete::definitions::errors::DeclarationException>),
    /// `OperatorError`: the mixfix parser could not parse an application, a
    /// left-hand side or a pattern.
    OperatorError(Range, Box<crate::concrete::operators::OperatorError>),
    /// Repeated or otherwise malformed import directive.
    BadImportDirective(Range, Box<ImportDirectiveProblem>),

    /// `RepeatedVariablesInPattern`: a user-written pattern variable occurs
    /// more than once where upstream's `checkPatternLinearity` forbids it.
    ///
    /// Note that an ordinary clause left-hand side is *not* one of those
    /// places: `f x x = x` is accepted by the scope checker and rejected
    /// later, by `TypeChecking.Rules.LHS.checkPatternLinearity`, which can
    /// see whether the two occurrences are provably equal.  The four places
    /// `ConcreteToAbstract` checks are a binder's pattern, a `let` pattern
    /// binding, a pattern synonym, and a `with`/`rewrite` pattern.
    RepeatedVariablesInPattern(List1<CName>),
    /// `NotAllowedInDotPatterns`.
    NotAllowedInDotPatterns(Range, NotAllowedInDotPatterns),
    /// `InvalidPattern`: this concrete pattern is not a pattern at all.
    InvalidPattern(Range, Box<crate::concrete::Pattern>),
    /// `InvalidDottedExpression`: `.e` outside a postfix-projection position.
    InvalidDottedExpression(Range),
    /// `IllegalHidingInPostfixProjection`: `e {.p}` or `e ⦃ .p ⦄`.
    IllegalHidingInPostfixProjection(Range, Box<crate::concrete::Expr>),
    /// `NotAValidLetExpression`.
    NotAValidLetExpression(Range, NotAValidLetExpression),
    /// `NotAValidLetBinding (Maybe NotAValidLetBinding)`.
    ///
    /// The reason is optional upstream too — `notAValidLetBinding Nothing` is
    /// what the `lambda` helper of `scopeCheckLetDef` raises for a left-hand
    /// side argument that is not a pattern a `let` may bind.
    NotAValidLetBinding(Range, Option<NotAValidLetBinding>),

    /// `AsPatternInPatternSynonym`.
    AsPatternInPatternSynonym(Range),
    /// `DotPatternInPatternSynonym`.
    DotPatternInPatternSynonym(Range),
    /// `UnusedVariableInPatternSynonym`: a parameter the right-hand side does
    /// not bind as a pattern variable.
    UnusedVariableInPatternSynonym(CName),
    /// `IllegalInstanceVariableInPatternSynonym`.
    IllegalInstanceVariableInPatternSynonym(CName),
    /// `PatternSynonymArgumentShadows`.
    PatternSynonymArgumentShadows(ConstructorOrPatternSynonym, CName, List1<AbstractName>),
    /// `UnboundVariablesInPatternSynonym`: the right-hand side binds a
    /// variable that is not one of the parameters.
    UnboundVariablesInPatternSynonym(List1<Name>),

    /// `DuplicateConstructors`: two constructors of one data type share a name.
    DuplicateConstructors(List1<CName>),
    /// `DuplicateFields`: two fields of one record share a name.
    DuplicateFields(List1<CName>),
    /// `PrivateRecordField`: `private` in front of a `field`.
    PrivateRecordField(Range),
    /// `NotValidBeforeField`: a declaration in a record before its last
    /// `field` that cannot become part of the constructor's telescope.
    NotValidBeforeField(Range),
    /// `DefinitionInDifferentModule`: the definition of a data or record type
    /// is not in the module its signature was declared in.
    DefinitionInDifferentModule(Range, Box<QName>),
    /// `NamedWhereModuleUnderWith`: `module M where` under `with`/`rewrite`.
    NamedWhereModuleUnderWith(Range),
    /// `GeneralizeNotSupportedHere`: a `variable` used where there is nowhere
    /// to generalise it to.
    GeneralizeNotSupportedHere(Range, Box<QName>),
    /// `GeneralizedVarInLetOpenedModule`.
    GeneralizedVarInLetOpenedModule(Range, Box<QName>),

    /// `CannotQuote` (`Options/Errors.hs`): a `quote` in a **pattern** whose
    /// argument is not a single visible identifier.
    ///
    /// Upstream raises this from the scope checker, not the type checker —
    /// `ConcreteToAbstract.hs`'s `AppP (QuoteP _) p` arm turns a good
    /// `quote x` straight into `A.LitP (LitQName x)`, so every bad one has to
    /// be rejected right there, before any type is known.  The *term*-level
    /// `quote` raises the same five tags from `agda_tc::rules::term`; see
    /// [`crate::abstract_syntax::CannotQuote`], which both sides share.
    ///
    /// This is **not** a [`ScopeError::Unsupported`]: Agda itself rejects
    /// every program that reaches it, and `test/Fail` has five goldens
    /// (`QuotePattern`, `QuotePatternAbsurd`, `QuotePatternHidden`,
    /// `QuotePatternLiteral`, `QuotePatternWildcard`) naming these tags.
    CannotQuote(Range, crate::abstract_syntax::CannotQuote),

    /// A construct this port does not handle yet.
    ///
    /// Distinguished from every other variant precisely so that a coverage
    /// sweep can tell "ragda rejects this program" from "ragda has not been
    /// taught this program".  It is never produced for input Agda itself
    /// rejects.
    Unsupported(Range, &'static str),

    /// `DoNotationError`: a `do` block that cannot be desugared.
    ///
    /// Upstream raises this from `Agda.Syntax.DoNotation` for exactly two
    /// situations, and the message is the payload rather than an enum because
    /// upstream's `DoNotationError` carries a `String` too: the block's last
    /// statement is neither an expression nor an absurd match, or one of
    /// `_>>=_` / `_>>_` is not in scope.  Both are errors Agda itself raises,
    /// so this is *not* an [`ScopeError::Unsupported`] and must not be
    /// counted as one.
    DoNotationError(Range, String),
}

/// `fsep` of a non-empty list: the items separated by single spaces.
///
/// Upstream's `fsep` would line-break a long list; the error bodies here are
/// one line, so this is `unwords`, which is what `fsep` degrades to for the
/// short lists these errors carry.
struct Spaced<'a, A>(&'a List1<A>);

impl<A: std::fmt::Display> std::fmt::Display for Spaced<'_, A> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, x) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(" ")?;
            }
            write!(f, "{x}")?;
        }
        Ok(())
    }
}

/// `Agda.Interaction.Options.Errors.NotAllowedInDotPatterns`: the things a dot
/// pattern may not contain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotAllowedInDotPatterns {
    /// `LetExpressions`.
    LetExpressions,
    /// `PatternLambdas`.
    PatternLambdas,
}

impl NotAllowedInDotPatterns {
    /// `"NotAllowedInDotPatterns." ++ notAllowedInDotPatternsString`.
    fn error_name(self) -> &'static str {
        match self {
            NotAllowedInDotPatterns::LetExpressions => "NotAllowedInDotPatterns.LetExpressions",
            NotAllowedInDotPatterns::PatternLambdas => "NotAllowedInDotPatterns.PatternLambdas",
        }
    }

    /// `verb` in `Agda.TypeChecking.Errors`.
    fn verbalize(self) -> &'static str {
        match self {
            NotAllowedInDotPatterns::LetExpressions => "Let expressions",
            NotAllowedInDotPatterns::PatternLambdas => "Pattern lambdas",
        }
    }
}

/// `Agda.Interaction.Options.Errors.NotAValidLetExpression`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotAValidLetExpression {
    /// `MissingBody`: `let ds` with no `in e`, outside a `do` block.
    MissingBody,
}

/// `Agda.Interaction.Options.Errors.NotAValidLetBinding`: the reasons a
/// declaration cannot be a `let` binding.
///
/// Upstream's enum has two further constructors, `EllipsisNotAllowed` and
/// `WithPatternsNotAllowed`, commented out with the note "These cannot be
/// triggered".  They are left out here for the same reason: the `parseLHS`
/// of a `let` clause cannot return an `LHSEllipsis` or an `LHSWith`, because
/// a `let` clause is parsed with no `with`-expressions and no `...`.  That is
/// checked at the call site, which matches `C.LHS` with both lists empty
/// before it parses anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotAValidLetBinding {
    /// `MissingRHS`: `let f x` with an absurd right-hand side.
    MissingRHS,
    /// `NotAValidLetPattern`: `let (f x) = e`, say — a pattern that is not
    /// one a `let` may match on.
    NotAValidLetPattern,
    /// `WhereClausesNotAllowed`.
    WhereClausesNotAllowed,
    /// `CopatternsNotAllowed`: `let f .fst = e`.
    CopatternsNotAllowed,
}

impl NotAValidLetBinding {
    /// `"NotAValidLetBinding." ++ notAValidLetBindingString`.
    fn error_name(self) -> &'static str {
        match self {
            NotAValidLetBinding::MissingRHS => "NotAValidLetBinding.MissingRHS",
            NotAValidLetBinding::NotAValidLetPattern => "NotAValidLetBinding.NotAValidLetPattern",
            NotAValidLetBinding::WhereClausesNotAllowed => {
                "NotAValidLetBinding.WhereClausesNotAllowed"
            }
            NotAValidLetBinding::CopatternsNotAllowed => "NotAValidLetBinding.CopatternsNotAllowed",
        }
    }

    /// `verbalizeNotAValidLetBinding`.
    fn verbalize(self) -> &'static str {
        match self {
            NotAValidLetBinding::MissingRHS => "Missing right hand side in let binding",
            NotAValidLetBinding::NotAValidLetPattern => "Not a valid let pattern",
            NotAValidLetBinding::WhereClausesNotAllowed => {
                "`where` clauses not allowed in let bindings"
            }
            NotAValidLetBinding::CopatternsNotAllowed => "Copatterns not allowed in let bindings",
        }
    }
}

impl NotAValidLetExpression {
    /// `"NotAValidLetExpression." ++ notAValidLetExpressionString`.
    fn error_name(self) -> &'static str {
        match self {
            NotAValidLetExpression::MissingBody => "NotAValidLetExpression.MissingBody",
        }
    }

    /// `verbalizeNotAValidLetExpression`.
    fn verbalize(self) -> &'static str {
        match self {
            NotAValidLetExpression::MissingBody => "Missing body in let-expression",
        }
    }
}

/// What a `ClashingDefinition` clashed with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClashingWith {
    /// `ClashingAbstractName`.
    AbstractName(Box<AbstractName>),
    /// `ClashingQName`.
    QName(Box<QName>),
}

impl ScopeError {
    /// The range to report the error at.
    pub fn range(&self) -> Range {
        match self {
            ScopeError::NotInScope(q)
            | ScopeError::NoSuchModule(q)
            | ScopeError::AmbiguousName(q, _)
            | ScopeError::AmbiguousModule(q, _)
            | ScopeError::ClashingDefinition(q, _) => q.range(),
            ScopeError::ShadowedModule(x, _) => x.range(),
            ScopeError::ConstructorNameOfNonRecord(_) => Range::None,
            ScopeError::ClashingModule(m, _) => m.range(),
            ScopeError::QualifiedLocalModule(r)
            | ScopeError::MissingTypeSignature(r)
            | ScopeError::DeclarationsAfterTopLevelModule(r)
            | ScopeError::IllegalDeclarationBeforeTopLevelModule(r)
            | ScopeError::IllegalLetInTelescope(r)
            | ScopeError::IllegalPatternInTelescope(r)
            | ScopeError::OperatorError(r, _)
            | ScopeError::BadImportDirective(r, _)
            | ScopeError::NotAllowedInDotPatterns(r, _)
            | ScopeError::InvalidPattern(r, _)
            | ScopeError::InvalidDottedExpression(r)
            | ScopeError::IllegalHidingInPostfixProjection(r, _)
            | ScopeError::NotAValidLetExpression(r, _)
            | ScopeError::NotAValidLetBinding(r, _)
            | ScopeError::AsPatternInPatternSynonym(r)
            | ScopeError::DotPatternInPatternSynonym(r)
            | ScopeError::PrivateRecordField(r)
            | ScopeError::NotValidBeforeField(r)
            | ScopeError::DefinitionInDifferentModule(r, _)
            | ScopeError::NamedWhereModuleUnderWith(r)
            | ScopeError::GeneralizeNotSupportedHere(r, _)
            | ScopeError::GeneralizedVarInLetOpenedModule(r, _)
            | ScopeError::DoNotationError(r, _)
            | ScopeError::CannotQuote(r, _)
            | ScopeError::Unsupported(r, _) => r.clone(),
            // `setCurrentRange bad`: upstream reports the whole run of
            // offending names, so the range is their union.
            ScopeError::RepeatedVariablesInPattern(xs)
            | ScopeError::DuplicateConstructors(xs)
            | ScopeError::DuplicateFields(xs) => {
                xs.iter().fold(Range::None, |r, x| r.fuse(&x.range()))
            }
            ScopeError::UnboundVariablesInPatternSynonym(xs) => {
                xs.iter().fold(Range::None, |r, x| r.fuse(&x.range()))
            }
            ScopeError::UnusedVariableInPatternSynonym(x)
            | ScopeError::IllegalInstanceVariableInPatternSynonym(x)
            | ScopeError::PatternSynonymArgumentShadows(_, x, _) => x.range(),
            ScopeError::FixityError(_) | ScopeError::NicifierError(_) => Range::None,
        }
    }

    /// The `ErrorName` upstream renders in `--only-scope-checking` output.
    pub fn name(&self) -> &'static str {
        match self {
            ScopeError::NotInScope(_) => "NotInScope",
            ScopeError::NoSuchModule(_) => "NoSuchModule",
            ScopeError::AmbiguousName(..) => "AmbiguousName",
            ScopeError::AmbiguousModule(..) => "AmbiguousModule",
            ScopeError::ConstructorNameOfNonRecord(_) => "ConstructorNameOfNonRecord",
            ScopeError::ClashingDefinition(..) => "ClashingDefinition",
            ScopeError::ClashingModule(..) => "ClashingModule",
            ScopeError::ShadowedModule(..) => "ShadowedModule",
            ScopeError::QualifiedLocalModule(_) => "QualifiedLocalModule",
            ScopeError::MissingTypeSignature(_) => "MissingTypeSignature",
            ScopeError::DeclarationsAfterTopLevelModule(_) => "DeclarationsAfterTopLevelModule",
            ScopeError::IllegalDeclarationBeforeTopLevelModule(_) => {
                "IllegalDeclarationBeforeTopLevelModule"
            }
            ScopeError::IllegalLetInTelescope(_) => "IllegalLetInTelescope",
            ScopeError::IllegalPatternInTelescope(_) => "IllegalPatternInTelescope",
            ScopeError::FixityError(_) => "MultipleFixityDecls",
            ScopeError::NicifierError(_) => "NicifierError",
            ScopeError::OperatorError(..) => "OperatorError",
            ScopeError::BadImportDirective(..) => "BadImportDirective",
            ScopeError::RepeatedVariablesInPattern(_) => "RepeatedVariablesInPattern",
            ScopeError::NotAllowedInDotPatterns(_, w) => w.error_name(),
            ScopeError::InvalidPattern(..) => "InvalidPattern",
            ScopeError::InvalidDottedExpression(_) => "InvalidDottedExpression",
            ScopeError::IllegalHidingInPostfixProjection(..) => "IllegalHidingInPostfixProjection",
            ScopeError::NotAValidLetExpression(_, w) => w.error_name(),
            ScopeError::NotAValidLetBinding(_, w) => match w {
                Some(w) => w.error_name(),
                None => "NotAValidLetBinding",
            },
            ScopeError::AsPatternInPatternSynonym(_) => "AsPatternInPatternSynonym",
            ScopeError::DotPatternInPatternSynonym(_) => "DotPatternInPatternSynonym",
            ScopeError::UnusedVariableInPatternSynonym(_) => "UnusedVariableInPatternSynonym",
            ScopeError::IllegalInstanceVariableInPatternSynonym(_) => {
                "IllegalInstanceVariableInPatternSynonym"
            }
            ScopeError::PatternSynonymArgumentShadows(k, ..) => match k {
                ConstructorOrPatternSynonym::IsConstructor => {
                    "PatternSynonymArgumentShadows.Constructor"
                }
                ConstructorOrPatternSynonym::IsPatternSynonym => {
                    "PatternSynonymArgumentShadows.PatternSynonym"
                }
            },
            ScopeError::UnboundVariablesInPatternSynonym(_) => "UnboundVariablesInPatternSynonym",
            ScopeError::DuplicateConstructors(_) => "DuplicateConstructors",
            ScopeError::DuplicateFields(_) => "DuplicateFields",
            ScopeError::PrivateRecordField(_) => "PrivateRecordField",
            ScopeError::NotValidBeforeField(_) => "NotValidBeforeField",
            ScopeError::DefinitionInDifferentModule(..) => "DefinitionInDifferentModule",
            ScopeError::NamedWhereModuleUnderWith(_) => "NamedWhereModuleUnderWith",
            ScopeError::GeneralizeNotSupportedHere(..) => "GeneralizeNotSupportedHere",
            ScopeError::GeneralizedVarInLetOpenedModule(..) => "GeneralizedVarInLetOpenedModule",
            ScopeError::DoNotationError(..) => "DoNotationError",
            ScopeError::CannotQuote(_, w) => w.error_name(),
            ScopeError::Unsupported(..) => "Unsupported",
        }
    }
}

impl std::fmt::Display for ScopeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ScopeError::NotInScope(q) => write!(f, "Not in scope: {q}"),
            ScopeError::NoSuchModule(q) => write!(f, "No such module {q}"),
            ScopeError::AmbiguousName(q, _) => write!(f, "Ambiguous name {q}"),
            ScopeError::AmbiguousModule(q, _) => write!(f, "Ambiguous module name {q}"),
            ScopeError::ConstructorNameOfNonRecord(r) => {
                write!(f, "{r} is not a record type")
            }
            ScopeError::ClashingDefinition(q, _) => write!(f, "Multiple definitions of {q}"),
            ScopeError::ClashingModule(m, n) => {
                write!(f, "Duplicate definition of module {m} and {n}")
            }
            ScopeError::ShadowedModule(x, _) => {
                write!(f, "Duplicate definition of module {x}")
            }
            ScopeError::QualifiedLocalModule(_) => {
                f.write_str("Local modules cannot have qualified names")
            }
            ScopeError::MissingTypeSignature(_) => {
                f.write_str("Missing type signature for left hand side")
            }
            ScopeError::DeclarationsAfterTopLevelModule(_) => {
                f.write_str("No declarations allowed after top-level module")
            }
            ScopeError::IllegalDeclarationBeforeTopLevelModule(_) => {
                f.write_str("Illegal declaration(s) before top-level module")
            }
            // Upstream (`Errors.hs:723`/`:728`) prints the offending binding
            // itself -- "(let open Star) is not allowed in a telescope here."
            // -- but neither variant carries it, only its `Range`, so the
            // subject is left out.  Splitting the *name* is what this is for;
            // the body stays as unspecific as it already was.
            ScopeError::IllegalLetInTelescope(_) => {
                f.write_str("A let binding is not allowed in a telescope here")
            }
            ScopeError::IllegalPatternInTelescope(_) => {
                f.write_str("A pattern is not allowed in a telescope here")
            }
            ScopeError::FixityError(_) => f.write_str("Multiple fixity or polarity declarations"),
            ScopeError::NicifierError(e) => write!(f, "{e:?}"),
            ScopeError::OperatorError(..) => f.write_str("Could not parse the application"),
            ScopeError::BadImportDirective(..) => f.write_str("Bad import directive"),
            ScopeError::RepeatedVariablesInPattern(xs) => {
                write!(f, "Repeated variables in pattern: {}", Spaced(xs))
            }
            ScopeError::NotAllowedInDotPatterns(_, w) => {
                write!(f, "{} are not allowed in dot patterns", w.verbalize())
            }
            ScopeError::InvalidPattern(_, p) => {
                let p = crate::common::pretty::pretty_show(p.as_ref());
                write!(f, "{p} is not a valid pattern")
            }
            ScopeError::InvalidDottedExpression(_) => f.write_str("Invalid dotted expression"),
            ScopeError::IllegalHidingInPostfixProjection(_, e) => {
                let e = crate::common::pretty::pretty_show(e.as_ref());
                write!(f, "Illegal hiding in postfix projection {e}")
            }
            ScopeError::NotAValidLetExpression(_, w) => f.write_str(w.verbalize()),
            ScopeError::NotAValidLetBinding(_, w) => f.write_str(match w {
                Some(w) => w.verbalize(),
                None => "Not a valid let binding",
            }),
            ScopeError::AsPatternInPatternSynonym(_) => {
                f.write_str("@-patterns are not allowed in pattern synonyms")
            }
            ScopeError::DotPatternInPatternSynonym(_) => f.write_str(
                "Dot or equality patterns are not allowed in pattern synonyms. \
                 Maybe use '_' instead.",
            ),
            ScopeError::UnusedVariableInPatternSynonym(x) => {
                write!(f, "Unused variable in pattern synonym: {x}")
            }
            ScopeError::IllegalInstanceVariableInPatternSynonym(x) => write!(
                f,
                "Variable is bound as instance in pattern synonym, \
                 but does not resolve as instance in pattern: {x}"
            ),
            ScopeError::PatternSynonymArgumentShadows(k, x, ys) => write!(
                f,
                "Pattern synonym variable {x} shadows {k} defined at: {}",
                ys.head().name.name.binding_site
            ),
            ScopeError::UnboundVariablesInPatternSynonym(xs) => {
                write!(f, "Unbound variables in pattern synonym: {}", Spaced(xs))
            }
            ScopeError::DuplicateConstructors(xs) => {
                let s = if xs.len() == 1 { "constructor" } else { "constructors" };
                write!(f, "Duplicate {s} in datatype: {}", Spaced(xs))
            }
            ScopeError::DuplicateFields(xs) => {
                let s = if xs.len() == 1 { "field" } else { "fields" };
                write!(f, "Duplicate {s} in record: {}", Spaced(xs))
            }
            ScopeError::PrivateRecordField(_) => f.write_str("Record fields cannot be private"),
            ScopeError::NotValidBeforeField(_) => {
                f.write_str("This declaration is illegal in a record before the last field")
            }
            ScopeError::DefinitionInDifferentModule(..) => {
                f.write_str("Definition in different module than its type signature")
            }
            ScopeError::NamedWhereModuleUnderWith(_) => f.write_str(
                "Named 'where' modules are disallowed under 'with' or 'rewrite' \
                 since Agda 2.9.0 (see https://github.com/agda/agda/issues/8698)",
            ),
            ScopeError::GeneralizeNotSupportedHere(_, x) => {
                write!(f, "Generalizable variable {x} is not supported here")
            }
            ScopeError::GeneralizedVarInLetOpenedModule(_, x) => write!(
                f,
                "Cannot use generalized variable from let-opened module: {}",
                x.name
            ),
            ScopeError::DoNotationError(_, msg) => f.write_str(msg),
            ScopeError::CannotQuote(_, w) => {
                use crate::abstract_syntax::CannotQuote as Q;
                match w {
                    Q::Nothing => write!(f, "quote must be applied to a defined name"),
                    Q::Hidden => write!(f, "quote cannot be applied to a hidden argument"),
                    Q::Ambiguous => write!(f, "quote: ambiguous name"),
                    Q::Expression | Q::Pattern => write!(f, "quote: not a defined name"),
                }
            }
            ScopeError::Unsupported(_, what) => write!(f, "unsupported by this port: {what}"),
        }
    }
}

impl ScopeWarning {
    /// The warning itself, with any [`ScopeWarning::InCall`] closure stripped.
    ///
    /// **Every match on a payload must go through this.**  A bare
    /// `match w { ScopeWarning::Nicifier(d) => … , _ => false }` silently
    /// stopped seeing a nicifier warning the moment warnings started carrying
    /// their frame, and the one in `agda_cli::warnings::fatal` decides whether
    /// `--safe` promotes an unsafe declaration warning to a rejection — so the
    /// failure mode of forgetting is a **wrong accept**, not a cosmetic one.
    ///
    /// One step, not a loop: `ScopeM::warn` is the only constructor of the
    /// variant and never wraps an already-wrapped warning.
    #[must_use]
    pub fn inner(&self) -> &ScopeWarning {
        match self {
            ScopeWarning::InCall(w, _) => w,
            w => w,
        }
    }
}

/// A non-fatal diagnostic from the scope checker.
///
/// Upstream these are `Warning` constructors posted with `scopeWarning`.  They
/// are collected rather than printed; the driver decides what to do with them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeWarning {
    /// `ShadowingInTelescope`.
    ShadowingInTelescope(List1<(CName, List2<Range>)>),
    /// A non-fatal `ImportDirectiveProblem`.
    ImportDirective(Box<ImportDirectiveProblem>),
    /// `UnknownNamesInFixityDecl` and friends, from
    /// `computeFixitiesAndPolarities`.
    Fixity(Box<crate::concrete::fixity::FixityWarning>),
    /// `NicifierIssue`.
    Nicifier(Box<crate::concrete::definitions::errors::DeclarationWarning>),
    /// `AbstractInLetBindings` etc.: a construct that is legal but useless
    /// where it is written.
    Useless(Range, &'static str),
    /// `SafeFlagPostulate x`: a `postulate` — or a let-bound axiom — written
    /// under `--safe` in a module that is not one of Agda's own builtins.
    ///
    /// `checkAllowedAxiom` (`ConcreteToAbstract.hs:2723`).  A member of
    /// `errorWarnings`, so `crate::warnings` turns it into exit 42.  The
    /// payload is the *range of the declaration* and the name as written, in
    /// that order, because that is what the golden prints: "Cannot postulate
    /// inhabitant with safe flag" pointed at `inhabitant : Empty`.
    SafeFlagPostulate(Range, CName),
    /// `Closure Warning`: a warning together with the `envCall` frame that was
    /// live when it was raised.
    ///
    /// Upstream's `TCWarning` *is* a closure — `warning'_`
    /// (`Agda/TypeChecking/Warnings.hs:112-123`) renders three documents, and
    /// the third is `prettyTCM c` where `c <- viewTC eCall`.  That third
    /// document is the `when scope checking the declaration …` block every
    /// `test/Succeed/*.warn` golden raised inside a declaration carries; of the
    /// 160, **109** have one.
    ///
    /// # Why a wrapping variant rather than a field on the list
    ///
    /// `ScopeM::warnings` is read by five modules and by the interface
    /// serialiser, all of which funnel through `agda_cli::warnings::named`.
    /// Wrapping keeps the element type — and therefore every one of those
    /// readers — unchanged, and gives `named` a single place to unwrap.
    ///
    /// **The nesting is depth one by construction**: [`ScopeM::warn`] is the
    /// only constructor and it never wraps a warning that is already wrapped
    /// (it asserts so in a debug build).  So `named`'s recursion into it is a
    /// single step and no derived `Clone`/`Drop`/`PartialEq` can recurse on
    /// user-sized data through this variant.
    ///
    /// The frame is shared rather than cloned per warning: the declaration it
    /// carries is already one clone per `to_abstract_decl`, and a file with
    /// twelve warnings under one declaration must not pay twelve more.
    InCall(Box<ScopeWarning>, std::rc::Rc<ScopeCall>),
    /// `Warning.ParseWarning` (`Agda.TypeChecking.Monad.Base`, the `Warning`
    /// data type; `warningName` dispatches to `parseWarningName` for it).
    ///
    /// A warning raised by the lexer or the parser rather than by the scope
    /// checker, carried here because this enum is what the driver's
    /// `getAllWarnings`/`classifyWarnings` step reads — upstream both kinds
    /// are constructors of the one `Warning` type and reach `errorWarnings`
    /// through the one `warningName`.  Without this arm nothing outside
    /// `crate::parser` could ever consume a [`ParseWarning`], and
    /// `OverlappingTokensWarning` — a member of `errorWarnings` — was
    /// detected and then dropped.
    ///
    /// [`ParseWarning`]: crate::parser::monad::ParseWarning
    Parse(Box<crate::parser::monad::ParseWarning>),
}

/// `ScopeM`'s result type: `TCM a` restricted to what the scope checker can do.
pub type ScopeResult<A> = Result<A, ScopeError>;

/* -------------------------------------------------------------------------- */
/* Options and environment                                                    */
/* -------------------------------------------------------------------------- */

/// The handful of `PragmaOptions` fields the scope checker reads.
///
/// # Deviation from the Haskell original
///
/// `pragmaOptions` is a 90-field record in `TCState`.  Copying it here would
/// duplicate the options table that `agda-tc` owns, so only the fields that
/// `Scope.Monad` and `ConcreteToAbstract` actually branch on are represented,
/// each named after the option it stands for.  A caller that has the real
/// options builds this from them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeOptions {
    /// `ShadowingInTelescope_ \`member\` warningSet`: emit
    /// [`ScopeWarning::ShadowingInTelescope`].
    pub warn_shadowing_in_telescope: bool,
    /// `optSafe`: reject the unsafe nicifier warnings instead of posting them.
    pub safe_mode: bool,
    /// `isBuiltinModuleWithSafePostulates` of the file being checked
    /// (`Monad/State.hs:419`), i.e. "this module is allowed to `postulate`
    /// even under `--safe`".
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream this is a lookup in `stBuiltinModuleIds`, a registry the
    /// driver fills by classifying every file it loads against
    /// `getPrimitiveLibDir` (`Library.hs`'s `classifyBuiltinModule_`).  There
    /// is no such registry here, so the caller computes the same predicate
    /// from the path — see `crate::pipeline`'s
    /// `builtin_module_with_safe_postulates` in `agda-cli` — and the scope
    /// checker reads the answer.
    ///
    /// Both upstream users of `isBuiltinModuleWithSafePostulates` read it,
    /// and there are exactly two: `checkAllowedAxiom`
    /// (`ConcreteToAbstract.hs:2727`), which gates
    /// [`ScopeWarning::SafeFlagPostulate`], and `niceDecls`'
    /// `safeButNotBuiltin` (`ConcreteToAbstract.hs:1623`), which gates the
    /// whole of `unsafePragma` — `PragmaCompiled` and the `SafeFlag*`
    /// pragma warnings.
    ///
    /// The second used to be wired to plain `safe_mode`, on the theory that
    /// over-rejecting inside a builtin module was the safe direction.  It is
    /// not a direction that was available: `Agda/Primitive/Cubical.agda` is
    /// `--safe` and carries six `COMPILE` pragmas, so the shipped prelude
    /// itself failed, and with it every file whose import cone reaches it.
    /// `translation::concrete_to_abstract::nice_decls` has the transcribed
    /// upstream code and the argument for why one field is right for both.
    pub builtin_module_with_safe_postulates: bool,
    /// `_optImportSorts`: the *field*, not the accessor.  Insert
    /// `open import Agda.Primitive using (Set)` at the top of every file.
    ///
    /// Read it through [`ScopeOptions::opt_import_sorts`], never directly:
    /// upstream's accessor is `collapseDefault . _optImportSorts &&
    /// optLoadPrimitives` (`Base.hs:432`), and the conjunct is what makes
    /// `--no-load-primitives` mean anything at scope-check time.
    pub import_sorts: bool,
    /// `_optLoadPrimitives`: `--no-load-primitives` turns it off.
    ///
    /// Upstream this gates `importPrimitiveModules`
    /// (`Interaction/Imports.hs:730`), which loads `Agda.Primitive` and
    /// `Agda.Primitive.Cubical` into the interface store, *and* — through the
    /// `optImportSorts` accessor — the implicit open in
    /// `translation::concrete_to_abstract::import_primitives`.  This port has
    /// no `importPrimitiveModules`: the only way `Agda.Primitive` reaches a
    /// file here is that implicit open, so the accessor is the whole of the
    /// flag's meaning and the second half is a no-op rather than a gap.
    pub load_primitives: bool,
    /// `optProp`: `Prop` is a sort, so `importPrimitives` brings it in too.
    pub prop: bool,
    /// `optTwoLevel`: likewise for `SSet`.
    pub two_level: bool,
    /// `UnusedImports` warnings are on: `registerModuleOpening` records.
    pub warn_unused_imports: bool,
}

impl Default for ScopeOptions {
    /// Agda's defaults: sorts are imported, nothing is safe-checked, and the
    /// two opt-in warnings are off.
    fn default() -> ScopeOptions {
        ScopeOptions {
            warn_shadowing_in_telescope: false,
            safe_mode: false,
            builtin_module_with_safe_postulates: false,
            import_sorts: true,
            load_primitives: true,
            prop: false,
            two_level: false,
            warn_unused_imports: false,
        }
    }
}

impl ScopeOptions {
    /// `optImportSorts` (`Interaction/Options/Base.hs:432`):
    ///
    /// ```haskell
    /// optImportSorts = collapseDefault . _optImportSorts && optLoadPrimitives
    /// ```
    ///
    /// The single question `import_primitives` asks, and the only reader of
    /// either field.  It is a method rather than two `&&`ed field reads at the
    /// call site so that the conjunction cannot be forgotten by the next
    /// caller: `--no-load-primitives` is a member of `unsafePragmaOptions`,
    /// and a file that opted out of the primitives must not be handed
    /// `Agda.Primitive`'s names — nor its module name.
    #[must_use]
    pub fn opt_import_sorts(&self) -> bool {
        self.import_sorts && self.load_primitives
    }
}

/// The scope checker's slice of `TCEnv`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScopeEnv {
    /// `envAbstractMode`: are we inside an `abstract` block?
    pub abstract_mode: bool,
    /// `envCheckingWhere`: are we directly inside a `where` block?
    pub checking_where: crate::concrete::WhereClause_,
    /// `envCurrentOpaqueId`, reduced to the one bit the scope checker reads
    /// from it: is there an enclosing `opaque` block?
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream carries the block's `OpaqueId` so that
    /// `stOpaqueBlocks` can record which declarations belong to which block,
    /// which is what the *type checker* consults to decide whether a name
    /// unfolds.  None of that is ported; the only reader here is
    /// `concrete_to_abstract`'s `not_affected_by_opaque`
    /// (`notAffectedByOpaque`), which asks `whenJustM` and throws the id
    /// away.  A `bool` is that question and nothing more, and it costs the
    /// environment one byte rather than four.
    pub in_opaque: bool,
    /// `envCurrentRange`, i.e. `setCurrentRange`.  Errors that carry no range
    /// of their own are reported here.
    pub range: Range,
    /// `envInsideDotPattern`.
    pub inside_dot_pattern: bool,
}

/* -------------------------------------------------------------------------- */
/* Imports                                                                    */
/* -------------------------------------------------------------------------- */

/// How to find out what another module exports.
///
/// This is the one service the scope checker needs that this crate cannot
/// provide: `import M` requires `M`'s public scope, which means finding,
/// reading and scope-checking another file.  Upstream that is
/// `Agda.Interaction.Imports.scopeCheckImport`, reached through `TCM`.
///
/// Keeping it a trait is what lets `Scope.Monad` live in `agda-syntax`: the
/// driver implements it, and the dependency points the right way.
pub trait ImportResolver {
    /// Load `x` and return the [`ModuleName`] it was given together with every
    /// [`Scope`] it and its submodules export.
    ///
    /// `Ok(None)` means "this module could not be found"; the caller decides
    /// whether that is fatal (it is, in a real run) or ignorable (it is, in a
    /// scope-only sweep over a corpus with no library path).
    fn resolve_import(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>>;
}

/// What [`ImportResolver::resolve_import`] hands back.
#[derive(Clone, Debug)]
pub struct ImportedScope {
    /// The abstract name of the imported module.
    pub name: ModuleName,
    /// Its scope and those of its submodules, to be merged into
    /// [`ScopeInfo::modules`].
    pub modules: Vec<(ModuleName, Scope)>,
}

/// The resolver that resolves nothing.
///
/// Every `import` becomes an empty module.  This is what a single-file
/// scope-check does, and it is the default so that `ScopeM::new` needs no
/// argument.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoImports;

impl ImportResolver for NoImports {
    fn resolve_import(&mut self, _x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        Ok(None)
    }
}

/* -------------------------------------------------------------------------- */
/* The monad                                                                  */
/* -------------------------------------------------------------------------- */

/// `type ScopeM = TCM`, restricted to the state a scope check reads and
/// writes.  See the module documentation for why this is a struct here and a
/// monad upstream.
pub struct ScopeM<'a> {
    /// `stScope`.
    pub scope: ScopeInfo,
    /// `stFreshNameId`.
    pub supply: NameIdSupply,
    /// `scopePolarities`: kept beside the scope because [`ScopeInfo`] does not
    /// carry it (see `scope::base`'s note on `scopePolarities`).
    pub polarities: Polarities,
    /// `stTCWarnings`, filtered to the scope checker's own warnings.
    pub warnings: Vec<ScopeWarning>,
    /// The `TCEnv` slice.
    pub env: ScopeEnv,
    /// The `PragmaOptions` slice.
    pub options: ScopeOptions,
    /// `stUnusedImports`.
    pub unused_imports: UnusedImportsState,
    /// The names `canHaveSuffixTest` accepts: the builtin sorts.
    ///
    /// # Deviation from the Haskell original
    ///
    /// `canHaveSuffixTest` asks the builtin table for `BUILTIN PROP`, `SET`,
    /// `STRICTSET` and their omega forms.  The builtin table belongs to the
    /// type checker, so instead whoever binds the sorts records them here;
    /// the scope checker's `importPrimitives` does exactly that.  Without it
    /// `Set₁` would not resolve, and a tenth of the corpus writes `Set₁`.
    pub sort_names: BTreeSet<QName>,
    /// `stGeneralizedVars`: the generalizable `variable`s seen so far, or
    /// `None` when there is nowhere to generalise to.
    ///
    /// `Some` exactly inside a `collectGeneralizables` bracket — the three
    /// places upstream opens one: a `forall`-generalised expression, a
    /// generalisable telescope, and a `data`/`record` signature.  For the
    /// first, the set is handed to `A.generalized`/`A.Generalize` and
    /// `TypeChecking/Generalize.hs` abstracts over it; for the other two it is
    /// dropped, because `createBoundNamesForGeneralizables` only exists to feed
    /// `generalizeTelescope`, which is not ported.
    ///
    /// The flag is also what `addGeneralizable` branches on, and without it a
    /// `variable` mentioned on a right-hand side is silently accepted (issues
    /// #7575, #3292b).
    pub generalized_vars: Option<BTreeSet<QName>>,
    /// The import service; see [`ImportResolver`].
    pub imports: &'a mut dyn ImportResolver,
    /// Modules that `import` mentioned but [`ImportResolver`] could not find.
    ///
    /// Not upstream: upstream a missing module is a fatal `FileNotFound`.  A
    /// scope-only sweep has no library path, so the names are recorded and the
    /// module is treated as empty; a real driver's resolver never returns
    /// `None` and this stays empty.
    pub unresolved_imports: Vec<CQName>,
    /// `stInteractionPoints`, the half `registerInteractionPoint` fills in.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream `registerInteractionPoint` is a `MonadInteractionPoints`
    /// action and writes straight into `stInteractionPoints`, because
    /// `ConcreteToAbstract` runs in `TCM`.  Here the scope checker is a
    /// separate crate with no `TCState`, so the ids and the ranges are
    /// accumulated here and the driver hands them to the type checker before
    /// it checks the module's own declarations
    /// (`agda_tc::meta_vars::register_interaction_point`).  The *ordering* is
    /// what has to be preserved and is: ids are handed out in the order the
    /// scope checker meets the `?`s, and an `InteractionId` is an index into
    /// this vector.
    ///
    /// This is load-bearing for soundness, not only for the editor protocol.
    /// A hole in a `where` block or in a clause the elaborator never reaches
    /// makes no metavariable at all, so a checker that only looked at its meta
    /// store would find nothing to object to and certify a file full of
    /// holes.  Registering at scope-check time is what makes those holes
    /// visible; see `agda-cli`'s `audit` `checkSolvedMetas` row.
    pub interaction_points: Vec<ScopeInteractionPoint>,
    /// The `traceCall` frame the *innermost failing* scope check was under, or
    /// `None` if no scope check has failed since the last one succeeded.
    ///
    /// Read by the driver after a failed scope check, to render upstream's
    /// `when scope checking …` trail.  See [`ScopeCall`] for what is and is
    /// not recorded, and `translation::concrete_to_abstract::to_abstract_decl`
    /// for the discipline that keeps this from going stale.
    pub error_call: Option<ScopeCall>,
    /// `envCall`, live: the `traceCall` frame the scope checker is *inside*
    /// right now, as opposed to [`ScopeM::error_call`], which is the frame an
    /// error came up through and is written only while a stack unwinds.
    ///
    /// The two are different questions and a warning needs this one: a warning
    /// does not unwind anything, so at the moment it is raised there is no
    /// failing frame to record — `error_call` is `None` and stays `None`.
    ///
    /// Maintained by `translation::concrete_to_abstract::to_abstract_decl`,
    /// which is the only writer: set on the way in, restored on the way out,
    /// so a nested declaration's frame wins while it is open and the enclosing
    /// one is back afterwards.  That is `traceCall`'s `local`, exactly.
    pub current_call: Option<std::rc::Rc<ScopeCall>>,
    /// How many brackets upstream would have pushed a `Call` for, and this
    /// port does not record, are on the path the current error came up.
    ///
    /// Non-zero means: *upstream's innermost frame here is one we did not
    /// record*, so [`ScopeM::error_call`] must stay empty rather than fall
    /// back to the enclosing declaration's.  See
    /// `translation::concrete_to_abstract::to_abstract_expr`, which is the
    /// only place that raises it, and `to_abstract_decl`, which is the only
    /// place that reads it.
    ///
    /// It is a *counter and not a flag* only so that the entry and exit are
    /// obviously balanced; nothing reads the magnitude.
    pub unrecorded_frames: u32,
}

/// `Call`, restricted to the constructors the **scope** checker pushes.
///
/// # Why this is not `agda_tc`'s `Call`
///
/// `Agda.TypeChecking.Monad.Base`'s `Call` has both kinds of constructor in
/// one type, because upstream's scope checker runs in `TCM` and shares
/// `envCall` with the type checker.  Here `ConcreteToAbstract` runs in
/// [`ScopeM`], which by construction knows nothing about `agda-tc` (see this
/// module's header), so the scope checker's half of `Call` lives here and
/// `agda_tc::monad::base::Call` keeps the type checker's half.  The two are
/// rendered by the same code path in `agda-cli` and never meet.
///
/// # What is recorded, and what is refused
///
/// Only `ScopeCheckDeclaration`.  Upstream also pushes `ScopeCheckExpr` on
/// **every** expression (`ConcreteToAbstract.hs:771`, `:783`, `:870`) and
/// `ScopeCheckLHS` on every left-hand side (`:3646`).  Haskell can do that for
/// free because the frame shares the very expression being checked; in Rust
/// the frame has to own its payload, and cloning every expression on the way
/// into the scope checker is a cost the whole corpus would pay so that six
/// `test/Fail` goldens could print a trail.  So those frames are **not**
/// recorded, and an error raised under one gets no trail rather than the
/// enclosing declaration's — which would name an outer call where the reader
/// expects the inner one.  Measured: 26 `Fail` goldens differ from this
/// build's output by nothing but a missing trail; 20 of them want a
/// declaration and 6 want an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScopeCall {
    /// `ScopeCheckDeclaration d`, already un-niced: upstream prints
    /// `notSoNiceDeclarations d`, not the `NiceDeclaration` itself.
    Declaration(List1<crate::concrete::Declaration>),
}

impl std::fmt::Display for ScopeCall {
    /// `PrettyTCM Call` (`Agda.TypeChecking.Pretty.Call`):
    ///
    /// ```haskell
    /// ScopeCheckDeclaration d ->
    ///   fsep (pwords "when scope checking the" ++ [ pluralS ds "declaration" ])
    ///     $$ nest 2 (vcat $ fmap pretty ds)
    ///   where ds = D.notSoNiceDeclarations d
    /// ```
    ///
    /// `pluralS` picks the plural from the length of `ds`, and `nest 2` is the
    /// two-space indent every golden shows.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ScopeCall::Declaration(ds) => {
                let plural = if ds.len() == 1 {
                    "declaration"
                } else {
                    "declarations"
                };
                write!(f, "when scope checking the {plural}")?;
                for d in ds.iter() {
                    // `nest 2` applied to a `vcat`: every line of every
                    // declaration is indented, not only the first.
                    for line in crate::common::pretty::pretty_show(d).lines() {
                        write!(f, "\n  {line}")?;
                    }
                }
                Ok(())
            }
        }
    }
}

/// One entry of [`ScopeM::interaction_points`]: upstream's `InteractionPoint`,
/// restricted to what the scope checker knows (`ipRange`).  `ipMeta`,
/// `ipSolved`, `ipClause` and `ipBoundary` are the type checker's and live in
/// `agda_tc::monad::state::InteractionPoint`.
#[derive(Clone, Debug, PartialEq)]
pub struct ScopeInteractionPoint {
    /// `ipRange`.
    pub range: Range,
}

impl<'a> ScopeM<'a> {
    /// A fresh scope state whose current module is the anonymous root one,
    /// exactly as `initScopeState` leaves it.
    pub fn new(imports: &'a mut dyn ImportResolver) -> ScopeM<'a> {
        ScopeM {
            scope: ScopeInfo::empty(),
            supply: NameIdSupply::new(ModuleNameHash::NONE),
            polarities: BTreeMap::new(),
            warnings: Vec::new(),
            env: ScopeEnv::default(),
            options: ScopeOptions::default(),
            unused_imports: UnusedImportsState::default(),
            sort_names: BTreeSet::new(),
            generalized_vars: None,
            imports,
            unresolved_imports: Vec::new(),
            interaction_points: Vec::new(),
            error_call: None,
            current_call: None,
            unrecorded_frames: 0,
        }
    }

    /// `registerInteractionPoint preciseRange r maybeId`: give this `?` an
    /// `InteractionId`, reusing the one already at this range if there is one.
    ///
    /// ```haskell
    /// registerInteractionPoint preciseRange r maybeId = do
    ///   m <- useR stInteractionPoints
    ///   if not preciseRange || isJust maybeId then continue m else do
    ///     Strict.caseMaybe (rangeFile r) (continue m) $ \ _ ->
    ///     caseMaybe (findInteractionPoint_ r m) (continue m) return
    /// ```
    ///
    /// `findInteractionPoint_` is upstream's own O(n) linear scan, and it is
    /// skipped for a range that does not come from a file (`rangeFile`) and
    /// for an explicitly numbered hole, because `refine` gives every point it
    /// creates the same range.  Both guards are reproduced.
    ///
    /// `maybe_id` is `C.QuestionMark`'s `Maybe Nat`: a `?` the *highlighter*
    /// numbered.  Upstream takes it verbatim rather than minting a fresh id,
    /// so a re-scope-check keeps the editor's numbering; a hole that big an
    /// id opens a gap in this vector, which is filled with points at
    /// [`Range::None`] so that an `InteractionId` stays an index.
    pub fn register_interaction_point(&mut self, r: Range, maybe_id: Option<Nat>) -> InteractionId {
        // A negative `?n` cannot index this vector; upstream's `InteractionId`
        // is an `Int` too and `BiMap` would simply hold it, but here an id is
        // an index, so a nonsense one is treated as absent rather than
        // panicking.  The parser never produces one (`?` is followed by
        // digits or by nothing).
        let maybe_id = maybe_id.filter(|n| *n >= 0);
        // `findInteractionPoint_`: reuse an unsolved point at the same range.
        // Nothing here can solve one, so the `ipSolved` filter is vacuous.
        if maybe_id.is_none() && !matches!(r, Range::None) && r.file().is_some() {
            if let Some(i) = self.interaction_points.iter().position(|ip| ip.range == r) {
                return InteractionId(i as Nat);
            }
        }
        let i = match maybe_id {
            Some(n) => n as usize,
            None => self.interaction_points.len(),
        };
        if self.interaction_points.len() <= i {
            self.interaction_points.resize(
                i + 1,
                ScopeInteractionPoint {
                    range: Range::None,
                },
            );
        }
        self.interaction_points[i] = ScopeInteractionPoint { range: r };
        InteractionId(i as Nat)
    }

    /// `collectGeneralizables`: run `k` with generalisation enabled, and report
    /// the `variable`s it mentioned.
    ///
    /// ```haskell
    /// collectGeneralizables m =
    ///   bracket_ open close $ do
    ///     m
    ///     s <- useScope scopeVarsToBind ... -- stGeneralizedVars
    /// ```
    ///
    /// An *inner* bracket returns the empty set and leaves the outer one
    /// collecting (`#5683: No nested generalization`), which is what makes
    /// `∀ {A} → …` inside a `variable`'s type generalise at the outer binder
    /// rather than at the inner one.
    pub fn collect_generalizables<A>(
        &mut self,
        k: impl FnOnce(&mut Self) -> A,
    ) -> (BTreeSet<QName>, A) {
        // `#5683: No nested generalization` — an inner bracket keeps the
        // outer set rather than starting a fresh one.
        if self.generalized_vars.is_some() {
            return (BTreeSet::new(), k(self));
        }
        self.generalized_vars = Some(BTreeSet::new());
        let a = k(self);
        let s = self.generalized_vars.take().unwrap_or_default();
        (s, a)
    }

    /// `addGeneralizable`: note a `variable` used here, or say why it cannot
    /// be generalised.
    pub fn add_generalizable(&mut self, d: &AbstractName) -> ScopeResult<()> {
        match d.kind {
            KindOfName::GeneralizeName => match &mut self.generalized_vars {
                // `Set.union`, left-biased: an already-recorded occurrence
                // keeps its range, so generalisation can sort by source
                // location (issue #3354).
                Some(s) => {
                    s.insert(d.name.clone());
                    Ok(())
                }
                None => Err(ScopeError::GeneralizeNotSupportedHere(
                    d.name.range(),
                    Box::new(d.name.clone()),
                )),
            },
            KindOfName::DisallowedGeneralizeName => {
                Err(ScopeError::GeneralizedVarInLetOpenedModule(
                    d.name.range(),
                    Box::new(d.name.clone()),
                ))
            }
            _ => Ok(()),
        }
    }

    /// `scopeWarning`, which is `warning'_` minus the printing:
    ///
    /// ```haskell
    /// c <- viewTC eCall
    /// p <- vcat [ header, prettyWarning w, prettyTCM c ]
    /// ```
    ///
    /// The frame is captured **here**, at the raise point, and never
    /// reconstructed afterwards — the rule `agda_cli::report::Diagnostic`'s
    /// `with_context` states for errors, applied to warnings for the same
    /// reason: an outer frame shown where the reader expects the inner one
    /// sends the reader to the wrong line.
    ///
    /// A warning raised while no declaration bracket is open — every
    /// `NicifierIssue`, because `niceDeclarations` runs before `toAbstract`
    /// and upstream's `envCall` is `Nothing` there — is stored bare.  That is
    /// not an omission: it is why `test/Succeed/Issue3361.warn`
    /// (`EmptyGeneralize`) and `Issue1886-relevance.warn`
    /// (`InvalidDataOrRecDefParameter`) have no `when …` block, and printing
    /// one for them would break two goldens this build already matches.
    pub fn warn(&mut self, w: ScopeWarning) {
        debug_assert!(
            !matches!(w, ScopeWarning::InCall(..)),
            "ScopeWarning::InCall is depth one: this is its only constructor"
        );
        let w = match &self.current_call {
            Some(c) => ScopeWarning::InCall(Box::new(w), std::rc::Rc::clone(c)),
            None => w,
        };
        self.warnings.push(w);
    }

    /// `setCurrentRange`.
    pub fn with_range<A>(&mut self, r: Range, k: impl FnOnce(&mut Self) -> A) -> A {
        if r.is_none() {
            return k(self);
        }
        let saved = std::mem::replace(&mut self.env.range, r);
        let a = k(self);
        self.env.range = saved;
        a
    }

    /* -- scopes ----------------------------------------------------------- */

    /// `getCurrentModule`.
    pub fn current_module(&self) -> ModuleName {
        super::state::get_current_module(&self.scope)
    }

    /// `setCurrentModule`.
    pub fn set_current_module(&mut self, m: ModuleName) {
        let s = std::mem::take(&mut self.scope);
        self.scope = super::state::set_current_module(s, m);
    }

    /// `getNamedScope`.
    ///
    /// Upstream this is `__IMPOSSIBLE__` when the module is unknown.  Here it
    /// returns an empty scope with the right name: the only way to reach the
    /// impossible case is an import the resolver did not provide, which the
    /// sweep harness deliberately allows.
    pub fn named_scope(&self, m: &ModuleName) -> Scope {
        self.scope.modules.get(m).cloned().unwrap_or_else(|| Scope {
            name: m.clone(),
            ..Scope::empty()
        })
    }

    /// `getCurrentScope`.
    pub fn current_scope(&self) -> Scope {
        self.named_scope(&self.current_module())
    }

    /// `modifyNamedScope`.
    pub fn modify_named_scope(&mut self, m: &ModuleName, f: impl FnOnce(Scope) -> Scope) {
        if let Some(s) = self.scope.modules.remove(m) {
            self.scope.modules.insert(m.clone(), f(s));
        }
    }

    /// `modifyCurrentScope`.
    pub fn modify_current_scope(&mut self, f: impl FnOnce(Scope) -> Scope) {
        let m = self.current_module();
        self.modify_named_scope(&m, f);
    }

    /// `recomputeInverseScope`.
    pub fn recompute_inverse_scope(&mut self) {
        let s = std::mem::take(&mut self.scope);
        self.scope = s.recompute_inverse_scope();
    }

    /// `createModule`.
    ///
    /// If the module already exists its contents are *merged*, not erased
    /// (issues #1770 and #3933).
    pub fn create_module(
        &mut self,
        b: Option<crate::scope::base::DataOrRecordModule>,
        m: ModuleName,
    ) {
        let s = self.current_scope();
        let mut parents = vec![s.name.clone()];
        parents.extend(s.parents.iter().cloned());
        let sm = Scope {
            name: m.clone(),
            parents,
            datatype_module: b,
            ..Scope::empty()
        };
        let merged = match self.scope.modules.remove(&m) {
            // `Map.insertWith mergeScope`: the *new* value is the first
            // argument of the combining function.
            Some(old) => merge_scope(sm, old),
            None => sm,
        };
        self.scope.modules.insert(m, merged);
        self.recompute_inverse_scope();
    }

    /// `isDatatypeModule`.
    pub fn is_datatype_module(
        &self,
        m: &ModuleName,
    ) -> Option<crate::scope::base::DataOrRecordModule> {
        self.scope.modules.get(m).and_then(|s| s.datatype_module)
    }

    /// `withCurrentModule`.
    pub fn with_current_module<A>(
        &mut self,
        new: ModuleName,
        k: impl FnOnce(&mut Self) -> A,
    ) -> A {
        let old = self.current_module();
        self.set_current_module(new);
        let a = k(self);
        self.set_current_module(old);
        a
    }

    /// `withContextPrecedence`.
    pub fn with_context_precedence<A>(&mut self, p: Precedence, k: impl FnOnce(&mut Self) -> A) -> A {
        let saved = self.scope.precedence.clone();
        self.scope.precedence = push_precedence(saved.clone(), p);
        let a = k(self);
        self.scope.precedence = saved;
        a
    }

    /* -- local variables -------------------------------------------------- */

    /// `getLocalVars`.
    pub fn local_vars(&self) -> LocalVars {
        self.scope.locals.clone()
    }

    /// `setLocalVars`.
    pub fn set_local_vars(&mut self, vs: LocalVars) {
        self.scope.set_locals(vs);
    }

    /// `withLocalVars`.
    pub fn with_local_vars<A>(&mut self, k: impl FnOnce(&mut Self) -> A) -> A {
        let saved = self.local_vars();
        let a = k(self);
        self.set_local_vars(saved);
        a
    }

    /// `localScope` (`Agda.TypeChecking.Monad.State.localScope`): run `k` and
    /// then put the *whole* scope back, not just the local variables.
    ///
    /// This is what `localToAbstract` uses
    /// (`Agda.Syntax.Translation.ConcreteToAbstract.localToAbstract`,
    /// `localToAbstract x ret = localScope $ ret =<< toAbstract x`).  It is
    /// stronger than [`ScopeM::with_local_vars`]: `recordConstructorType` may
    /// run a `let open M` while building the constructor telescope, and that
    /// binds names in the *scope*, not in the local-variable stack, so those
    /// bindings have to be rolled back too before the record body is scope
    /// checked a second time as ordinary declarations.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's `setScope` also reruns `updateInverseScopeMaps`; here the
    /// inverse maps are part of [`ScopeInfo`] and travel with the snapshot, so
    /// restoring is a plain assignment.  [`ScopeInfo`]'s maps are persistent
    /// (`OrdMap`), so the clone shares structure rather than copying it.
    pub fn local_scope<A>(&mut self, k: impl FnOnce(&mut Self) -> A) -> A {
        let saved = self.scope.clone();
        let a = k(self);
        self.scope = saved;
        a
    }

    /// `outsideLocalVars`: run `k` without the innermost `n` local variables,
    /// then put them back.  Used when binding generalizable variables.
    pub fn outside_local_vars<A>(&mut self, n: usize, k: impl FnOnce(&mut Self) -> A) -> A {
        let mut inner = self.local_vars();
        let rest = inner.split_off(n.min(inner.len()));
        self.set_local_vars(rest);
        let a = k(self);
        let mut vs = self.local_vars();
        inner.append(&mut vs);
        self.set_local_vars(inner);
        a
    }

    /// `withCheckNoShadowing`.
    pub fn with_check_no_shadowing<A>(&mut self, k: impl FnOnce(&mut Self) -> A) -> A {
        let old = self.local_vars();
        let a = k(self);
        let new = self.local_vars();
        self.check_no_shadowing(&old, &new);
        a
    }

    /// `checkNoShadowing`: warn if the variables added since `old` repeat a
    /// name.
    pub fn check_no_shadowing(&mut self, old: &LocalVars, new: &LocalVars) {
        if !self.options.warn_shadowing_in_telescope {
            return;
        }
        // `LocalVars` is an association list with the newest first, so the
        // difference is the *prefix* of `new`.  (Upstream says `dropEnd
        // (length old) new` because its list is in the same order.)
        let added = new.len().saturating_sub(old.len());
        let mut occs: BTreeMap<CName, Vec<Range>> = BTreeMap::new();
        for (x, _) in new.iter().take(added) {
            if x.is_no_name() {
                continue;
            }
            occs.entry(x.clone()).or_default().push(x.range());
        }
        let conflicts: Vec<(CName, List2<Range>)> = occs
            .into_iter()
            .filter_map(|(x, rs)| List2::from_vec(rs).map(|rs| (x, rs)))
            .collect();
        if let Some(cs) = List1::from_vec(conflicts) {
            self.warn(ScopeWarning::ShadowingInTelescope(cs));
        }
    }

    /// `getVarsToBind`.
    pub fn vars_to_bind(&self) -> &LocalVars {
        &self.scope.vars_to_bind
    }

    /// `addVarToBind`.
    pub fn add_var_to_bind(&mut self, x: CName, y: LocalVar) {
        self.scope.update_vars_to_bind(|vs| assoc_insert(vs, x, y));
    }

    /// `bindVarsToBind`: bind everything collected since the last call, all at
    /// once, so that variables of one block do not shadow each other.
    pub fn bind_vars_to_bind(&mut self) {
        let vars = std::mem::take(&mut self.scope.vars_to_bind);
        self.scope.update_locals(|mut ls| {
            let mut vs = vars;
            vs.append(&mut ls);
            vs
        });
    }

    /* -- fresh names ------------------------------------------------------ */

    /// `fresh :: ScopeM NameId`.
    pub fn fresh_name_id(&mut self) -> NameId {
        self.supply.fresh()
    }

    /// `freshAbstractName`.
    pub fn fresh_abstract_name(&mut self, fx: Fixity_, x: CName) -> Name {
        let i = self.fresh_name_id();
        let r = x.range();
        Name::make(i, x, r, fx, false)
    }

    /// `freshAbstractName_`.
    pub fn fresh_abstract_name_(&mut self, x: CName) -> Name {
        self.fresh_abstract_name(Fixity_::NONE, x)
    }

    /// `freshAbstractQName`.
    pub fn fresh_abstract_qname(&mut self, fx: Fixity_, x: CName) -> QName {
        let y = self.fresh_abstract_name(fx, x);
        QName::new(self.current_module(), y)
    }

    /// `freshAbstractQName'`: takes the fixity from the fixity table.
    pub fn fresh_abstract_qname_(&mut self, x: CName) -> QName {
        let fx = self.concrete_fixity(&x);
        self.fresh_abstract_qname(fx, x)
    }

    /// `freshQModule`.
    pub fn fresh_qmodule(&mut self, m: &ModuleName, x: CName) -> ModuleName {
        let y = self.fresh_abstract_name_(x);
        m.clone()
            .qualify_m(ModuleName::from_list1(List1::singleton(y)))
    }

    /// `freshConcreteName`: a name of the form `s<i>` that is not in scope.
    pub fn fresh_concrete_name(&mut self, r: Range, mut i: u32, s: &str) -> ScopeResult<CName> {
        loop {
            let cname = crate::concrete::name::simple_name(&format!("{s}{i}")).set_range(r.clone());
            if matches!(
                self.resolve_name(&CQName::QName(cname.clone()))?,
                ResolvedName::UnknownName
            ) {
                return Ok(cname);
            }
            i += 1;
        }
    }

    /* -- fixities --------------------------------------------------------- */

    /// `getConcreteFixity`.
    pub fn concrete_fixity(&self, x: &CName) -> Fixity_ {
        self.scope.fixities.get(x).cloned().unwrap_or(Fixity_::NONE)
    }

    /// `getConcretePolarity`.
    pub fn concrete_polarity(
        &self,
        x: &CName,
    ) -> Option<crate::concrete::fixity::PragmaPolarities> {
        self.polarities.get(x).cloned()
    }

    /// `computeFixitiesAndPolarities`: gather the fixity and syntax
    /// declarations of `ds`, install them for the duration of `k`, and put the
    /// old ones back.
    pub fn compute_fixities_and_polarities<A>(
        &mut self,
        warn: DoWarn,
        ds: &[crate::concrete::Declaration],
        k: impl FnOnce(&mut Self) -> ScopeResult<A>,
    ) -> ScopeResult<A> {
        let (fixs, pols) = fixities_and_polarities(self, warn, ds)?;
        // Upstream uses `locallyScope`, not `modifyScope`: fixities do not
        // affect the name sets, so the inverse maps need not be recomputed.
        let saved_f = std::mem::replace(&mut self.scope.fixities, fixs);
        let saved_p = std::mem::replace(&mut self.polarities, pols);
        let a = k(self);
        self.scope.fixities = saved_f;
        self.polarities = saved_p;
        a
    }

    /// `getNotation`: the notation of a name assumed to be in scope.
    pub fn notation(&mut self, x: &CQName, ns: &Set1<Name>) -> ScopeResult<NewNotation> {
        let r = self.resolve_name_(KindsOfNames::all(), Some(ns), x)?;
        let one = |xs: &List1<AbstractName>| {
            let ns: Vec<NewNotation> = xs
                .iter()
                .map(|d| names_to_notation(x.clone(), d.name.name.clone()))
                .collect();
            List1::from_vec(ns).map(|ns| merge_notations(ns).head().clone())
        };
        Ok(match &r {
            ResolvedName::VarName { var, .. } => names_to_notation(x.clone(), (**var).clone()),
            ResolvedName::DefinedName(_, d, _) => {
                names_to_notation(x.clone(), d.name.name.clone())
            }
            ResolvedName::FieldName(ds)
            | ResolvedName::ConstructorName(_, ds)
            | ResolvedName::PatternSynResName(ds) => {
                one(ds).expect("mergeNotations of a non-empty list is non-empty")
            }
            // Upstream: `__IMPOSSIBLE__`.  `getNotation` is only called for a
            // name the operator parser already found in the notation scope.
            ResolvedName::UnknownName => return Err(ScopeError::NotInScope(x.clone())),
        })
    }

    /* -- resolving -------------------------------------------------------- */

    /// `resolveName`.
    pub fn resolve_name(&mut self, x: &CQName) -> ScopeResult<ResolvedName> {
        self.resolve_name_(KindsOfNames::all(), None, x)
    }

    /// `resolveName'`.
    pub fn resolve_name_(
        &mut self,
        kinds: KindsOfNames,
        names: Option<&Set1<Name>>,
        x: &CQName,
    ) -> ScopeResult<ResolvedName> {
        match self.try_resolve_name(kinds, names, x) {
            Ok(r) => Ok(r),
            Err(crate::scope::base::NameResolutionError::IllegalAmbiguity(reason)) => Err(
                ScopeError::AmbiguousName(x.clone(), Box::new(reason)),
            ),
            Err(crate::scope::base::NameResolutionError::ConstrOfNonRecord(q, r)) => match r {
                ResolvedName::UnknownName => Err(ScopeError::NotInScope(q)),
                r => Err(ScopeError::ConstructorNameOfNonRecord(Box::new(r))),
            },
        }
    }

    /// `tryResolveName`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// `canHaveSuffixTest` needs the builtin table (`Set`, `Prop`, `SSet` and
    /// their `ω` forms), which lives in the type checker.  Until the builtins
    /// are threaded through, a suffixed name such as `Set₁` is looked up
    /// verbatim; `Set₁` resolves through the parser's own sort tokens, so this
    /// only shows up for a user-defined name ending in a subscript, where the
    /// verbatim lookup is what upstream does anyway.
    pub fn try_resolve_name(
        &self,
        kinds: KindsOfNames,
        names: Option<&Set1<Name>>,
        x: &CQName,
    ) -> Result<ResolvedName, crate::scope::base::NameResolutionError> {
        use crate::scope::base::NameResolutionError as NRE;

        let keep = |d: &AbstractName| match names {
            None => true,
            Some(ns) => ns.contains(&d.name.name),
        };

        // A local variable, unless the name is qualified.
        if let CQName::QName(y) = x {
            if let Some((_, var)) = self.scope.locals.iter().find(|(c, _)| c == y) {
                let shadowing: Vec<AbstractName> =
                    var.shadowed_by.iter().filter(|d| keep(d)).cloned().collect();
                return match List1::from_vec(shadowing) {
                    None => {
                        let mut z = var.var.clone();
                        z.concrete = y.clone();
                        Ok(ResolvedName::VarName {
                            var: Box::new(z),
                            binding_source: var.binding_source.clone(),
                        })
                    }
                    Some(ys) => Err(NRE::IllegalAmbiguity(
                        AmbiguousNameReason::AmbiguousLocalVar(Box::new(var.clone()), ys),
                    )),
                };
            }
        }

        let unqualified = x.unqualify();
        let upd = |d: &AbstractName| {
            let mut d = d.clone();
            d.name = QName::new(
                d.name.module_name.clone().set_range(unqualified.range()),
                {
                    let mut n = d.name.name.clone();
                    n.concrete = unqualified.clone();
                    n
                },
            );
            d
        };

        let possible: Vec<(AbstractName, Access)> = self
            .scope
            .scope_lookup_(x)
            .into_iter()
            .filter(|(d, _): &(AbstractName, Access)| keep(d) && kinds.contains(d.kind))
            .collect();

        // The suffixed reading: `Set₁` is `Set` with `Suffix 1`.  Only the
        // builtin sorts may carry a suffix (`canHaveSuffixTest`), which here
        // means the names [`ScopeM::sort_names`] recorded.
        let suffixed: Option<(Suffix, List1<(AbstractName, Access)>)> = (|| {
            let (base, suffix) = strip_suffix(x)?;
            let suffix = match suffix {
                CSuffix::Prime(_) => return None,
                CSuffix::Index(i) | CSuffix::Subscript(i) => Suffix::Suffix(i as i64),
            };
            let ds: Vec<(AbstractName, Access)> = self
                .scope
                .scope_lookup_(&base)
                .into_iter()
                .filter(|(d, _): &(AbstractName, Access)| {
                    keep(d) && kinds.contains(d.kind) && self.sort_names.contains(&d.name)
                })
                .collect();
            List1::from_vec(ds).map(|ds| (suffix, ds))
        })();

        let Some(((d0, a0), rest)) = possible.split_first().map(|(h, t)| (h.clone(), t)) else {
            // Nothing found under the written name; try the suffixed reading.
            if let Some((suffix, ds)) = suffixed {
                let unq = base_name_of(x);
                let upd_s = |d: &AbstractName| {
                    let mut d = d.clone();
                    d.name = QName::new(d.name.module_name.clone().set_range(x.range()), {
                        let mut n = d.name.name.clone();
                        n.concrete = unq.clone();
                        n
                    });
                    d
                };
                return match ds.as_slice() {
                    [(d, a)] => Ok(ResolvedName::DefinedName(
                        a.clone(),
                        Box::new(upd_s(d)),
                        suffix,
                    )),
                    [(d1, _), (d2, _), rest @ ..] => Err(NRE::IllegalAmbiguity(
                        AmbiguousNameReason::AmbiguousDeclName(List2::new(
                            d1.clone(),
                            d2.clone(),
                            rest.iter().map(|(d, _)| d.clone()).collect(),
                        )),
                    )),
                    [] => unreachable!("List1 is non-empty"),
                };
            }
            // Nothing found.  `R.constructor` gets a better message.
            if let Some(r) = is_record_constructor(x) {
                return match self.try_resolve_name(KindsOfNames::all(), None, &r)? {
                    ResolvedName::DefinedName(_, d, _) if d.kind == KindOfName::RecName => {
                        Ok(ResolvedName::UnknownName)
                    }
                    ResolvedName::UnknownName
                        if !self
                            .scope
                            .scope_lookup::<AbstractModule>(&r)
                            .is_empty() =>
                    {
                        Ok(ResolvedName::UnknownName)
                    }
                    recd => Err(NRE::ConstrOfNonRecord(r, recd)),
                };
            }
            return Ok(ResolvedName::UnknownName);
        };

        let all: Vec<AbstractName> = std::iter::once(d0.clone())
            .chain(rest.iter().map(|(d, _)| d.clone()))
            .collect();

        // All constructors?
        let inductions: Option<BTreeSet<crate::common::Induction>> = all
            .iter()
            .map(|d| crate::scope::base::is_con_name(d.kind))
            .collect();
        if let (Some(is), None) = (inductions, &suffixed) {
            return Ok(ResolvedName::ConstructorName(
                is,
                List1::from_vec(all.iter().map(upd).collect()).expect("non-empty"),
            ));
        }
        if suffixed.is_none() && all.iter().all(|d| d.kind == KindOfName::FldName) {
            return Ok(ResolvedName::FieldName(
                List1::from_vec(all.iter().map(upd).collect()).expect("non-empty"),
            ));
        }
        if suffixed.is_none() && all.iter().all(|d| d.kind == KindOfName::PatternSynName) {
            return Ok(ResolvedName::PatternSynResName(
                List1::from_vec(all.iter().map(upd).collect()).expect("non-empty"),
            ));
        }
        match (&suffixed, rest.split_first()) {
            (None, None) => Ok(ResolvedName::DefinedName(
                a0,
                Box::new(upd(&d0)),
                Suffix::NoSuffix,
            )),
            (Some((_, ss)), _) => Err(NRE::IllegalAmbiguity(
                AmbiguousNameReason::AmbiguousDeclName(List2::new(
                    d0,
                    ss.head().0.clone(),
                    rest.iter()
                        .map(|(d, _)| d.clone())
                        .chain(ss.tail().iter().map(|(d, _)| d.clone()))
                        .collect(),
                )),
            )),
            (None, Some(((d1, _), more))) => Err(NRE::IllegalAmbiguity(
                AmbiguousNameReason::AmbiguousDeclName(
                    List2::new(
                        d0,
                        d1.clone(),
                        more.iter().map(|(d, _)| d.clone()).collect(),
                    ),
                ),
            )),
        }
    }

    /// `resolveModule`.
    pub fn resolve_module(&mut self, x: &CQName) -> ScopeResult<AbstractModule> {
        let ms: Vec<AbstractModule> = self.scope.scope_lookup(x);
        match ms.split_first() {
            None => Err(ScopeError::NoSuchModule(x.clone())),
            Some((m, [])) => Ok(AbstractModule {
                name: m.name.clone().set_range(x.range()),
                lineage: m.lineage.clone(),
            }),
            Some((m, rest)) => Err(ScopeError::AmbiguousModule(
                x.clone(),
                List1::cons(m.name.clone(), rest.iter().map(|m| m.name.clone()).collect()),
            )),
        }
    }

    /* -- binding ---------------------------------------------------------- */

    /// `bindVariable`.
    pub fn bind_variable(&mut self, b: BindingSource, x: CName, y: Name) {
        self.scope
            .update_locals(|vs| assoc_insert(vs, x, LocalVar::new(y, b)));
    }

    /// `unbindVariable`: temporarily remove `x`, for non-recursive `let`.
    pub fn unbind_variable<A>(&mut self, x: &CName, k: impl FnOnce(&mut Self) -> A) -> A {
        let saved = self.local_vars();
        self.scope
            .update_locals(|vs| vs.into_iter().filter(|(c, _)| c != x).collect());
        let a = k(self);
        self.set_local_vars(saved);
        a
    }

    /// `bindName`.
    pub fn bind_name(
        &mut self,
        acc: Access,
        kind: KindOfName,
        x: CName,
        y: QName,
    ) -> ScopeResult<()> {
        self.bind_name_(acc, kind, NameMetadata::default(), x, y)
    }

    /// `bindName'`.
    pub fn bind_name_(
        &mut self,
        acc: Access,
        kind: KindOfName,
        meta: NameMetadata,
        x: CName,
        y: QName,
    ) -> ScopeResult<()> {
        match self.bind_name__(acc, kind, meta, x, y) {
            None => Ok(()),
            Some(e) => Err(e),
        }
    }

    /// `bindName''`: bind, and *return* the error rather than throwing it.
    pub fn bind_name__(
        &mut self,
        acc: Access,
        kind: KindOfName,
        meta: NameMetadata,
        x: CName,
        y: QName,
    ) -> Option<ScopeError> {
        let anonymous = x.is_no_name();
        if anonymous {
            // An anonymous binding replaces the previous one everywhere.
            let ms: Vec<ModuleName> = self.scope.modules.keys().cloned().collect();
            for m in ms {
                self.modify_named_scope(&m, |s| s.remove_name_from_scope(NameSpaceId::PrivateNS, &x));
            }
            self.recompute_inverse_scope();
        }

        let success = AbstractName {
            name: y.clone(),
            kind,
            lineage: WhyInScope::Defined,
            metadata: meta,
        };
        let clash = |w: ClashingWith| {
            ScopeError::ClashingDefinition(CQName::QName(x.clone()), Box::new(w))
        };
        let ambiguous = |f: fn(KindOfName) -> bool, ds: &List1<AbstractName>| {
            if f(kind) && ds.iter().all(|d| f(d.kind)) {
                Ok(success.clone())
            } else {
                Err(clash(ClashingWith::AbstractName(Box::new(
                    ds.head().clone(),
                ))))
            }
        };

        let r = match self.resolve_name(&CQName::QName(x.clone())) {
            Ok(r) => r,
            Err(e) => return Some(e),
        };
        let y_: Result<AbstractName, ScopeError> = if anonymous {
            Ok(success.clone())
        } else {
            match &r {
                ResolvedName::DefinedName(_, d, _) => Err(clash(ClashingWith::AbstractName(
                    Box::new((**d).clone()),
                ))),
                ResolvedName::VarName { var, .. } => Err(clash(ClashingWith::QName(Box::new(
                    (**var).clone().qualify_(),
                )))),
                ResolvedName::FieldName(ds) => ambiguous(|k| k == KindOfName::FldName, ds),
                ResolvedName::ConstructorName(_, ds) => {
                    ambiguous(|k| crate::scope::base::is_con_name(k).is_some(), ds)
                }
                ResolvedName::PatternSynResName(ds) => {
                    ambiguous(|k| k == KindOfName::PatternSynName, ds)
                }
                ResolvedName::UnknownName => Ok(success.clone()),
            }
        };

        let ns = if anonymous {
            NameSpaceId::PrivateNS
        } else {
            local_name_space(&acc)
        };
        match y_ {
            Ok(y_) => {
                let x2 = x.clone();
                self.modify_current_scope(|s| s.add_name_to_scope(ns, x2, y_.clone()));
                self.add_name_to_inverse_scope(kind, x, &y_);
                None
            }
            Err(e) => Some(e),
        }
    }

    /// `addNameToInverseScope`.
    fn add_name_to_inverse_scope(&mut self, kind: KindOfName, x: CName, y: &AbstractName) {
        let y_ = y.name.clone();
        self.scope.in_scope.insert(y_.clone());
        let entry = NameMapEntry::new(
            kind,
            List1::singleton(CQName::QName(x)),
        );
        let id = y_.name.id;
        let merged = match self.scope.inverse_name.get(&id) {
            Some(old) => old.clone().append(entry),
            None => entry,
        };
        self.scope.inverse_name.insert(id, merged);
    }

    /// `rebindName`: drop the old binding of `x` first.  Use with care; this
    /// is for `unquoteDecl`, where a name is quotable in the body and defined
    /// afterwards.
    pub fn rebind_name(
        &mut self,
        acc: Access,
        kind: KindOfName,
        meta: NameMetadata,
        x: CName,
        y: QName,
    ) -> ScopeResult<()> {
        let ns = local_name_space(&acc);
        if kind == KindOfName::ConName {
            let x2 = x.clone();
            self.modify_current_scope(|s| {
                s.map_scope_ns(
                    ns,
                    |names| {
                        let mut names = names;
                        if let Some(ds) = names.get(&x2).cloned() {
                            let kept: Vec<AbstractName> = ds
                                .into_iter()
                                .filter(|d| d.kind == KindOfName::ConName)
                                .collect();
                            match List1::from_vec(kept) {
                                Some(ds) => names.insert(x2.clone(), ds),
                                None => names.remove(&x2),
                            };
                        }
                        names
                    },
                    |ms| ms,
                    |is| is,
                )
            });
        } else {
            let x2 = x.clone();
            self.modify_current_scope(|s| s.remove_name_from_scope(ns, &x2));
        }
        self.recompute_inverse_scope();
        self.bind_name_(acc, kind, meta, x, y)
    }

    /// `bindModule`.
    pub fn bind_module(&mut self, acc: Access, x: CName, m: ModuleName) {
        let ns = local_name_space(&acc);
        self.modify_current_scope(|s| {
            s.add_module_to_scope(
                ns,
                x,
                AbstractModule {
                    name: m,
                    lineage: WhyInScope::Defined,
                },
            )
        });
        self.recompute_inverse_scope();
    }

    /// `bindQModule`: record a qualified module name in `scopeImports`.
    pub fn bind_qmodule(&mut self, _acc: Access, q: CQName, m: ModuleName) {
        self.modify_current_scope(|mut s| {
            s.imports.insert(q, m);
            s
        });
        self.recompute_inverse_scope();
    }

    /* -- import directives and opening ------------------------------------ */

    /// `applyImportDirectiveM`.
    ///
    /// The pure work is `apply_import_directive_checked`; this wrapper decides
    /// which of its diagnostics are fatal and which are warnings, exactly as
    /// upstream's `applyImportDirectiveM` does.
    pub fn apply_import_directive_m(
        &mut self,
        m: &CQName,
        dir: &CImportDirective,
        scope: Scope,
    ) -> ScopeResult<(CImportDirective, Scope)> {
        let (adir, s, problems) =
            crate::scope::base::apply_import_directive_checked(dir, scope);
        for p in problems {
            match p {
                // Fatal.
                ImportDirectiveProblem::RepeatedNamesInImportDirective(_)
                | ImportDirectiveProblem::DuplicateImports(_) => {
                    return Err(ScopeError::BadImportDirective(
                        m.range(),
                        Box::new(p),
                    ))
                }
                // Warnings; the offending names have already been dropped.
                p => self.warn(ScopeWarning::ImportDirective(Box::new(p))),
            }
        }
        Ok((adir, s))
    }

    /// `openModule_`.
    pub fn open_module_(
        &mut self,
        kwr: KwRange,
        kind: OpenKind,
        cm: &CQName,
        dir: &CImportDirective,
    ) -> ScopeResult<CImportDirective> {
        self.open_module(kwr, kind, None, cm, dir)
    }

    /// `openModule`.
    pub fn open_module(
        &mut self,
        kwr: KwRange,
        kind: OpenKind,
        mam: Option<ModuleName>,
        cm: &CQName,
        dir: &CImportDirective,
    ) -> ScopeResult<CImportDirective> {
        let current = self.current_module();
        let m = match mam {
            Some(m) => m,
            None => self.resolve_module(cm)?.name,
        };
        let acc = if dir.public_open.is_none() {
            NameSpaceId::PrivateNS
        } else if m.is_lt_child_module_of(&current) {
            NameSpaceId::PublicNS
        } else {
            NameSpaceId::ImportedNS
        };

        let opened = {
            let s = self.named_scope(&m);
            let s = match kind {
                // `noGeneralizedVarsIfLetOpen`.
                OpenKind::LetOpenModule => s.disallow_generalized_vars(),
                OpenKind::TopOpenModule => s,
            };
            // `dropRecordConstructorPseudoName`: `open R` must not bring the
            // pseudo-name into scope, only `R.constructor` may use it.
            let s = drop_record_constructor_pseudo_name(s);
            let cm2 = cm.clone();
            s.in_scope_because(move |w| WhyInScope::Opened(cm2.clone(), Box::new(w)))
        };
        let (adir, s_) = self.apply_import_directive_m(cm, dir, opened)?;

        crate::scope::unused_imports::register_module_opening(
            &mut self.unused_imports,
            self.options.warn_unused_imports,
            kwr,
            current,
            cm,
            dir,
            &s_,
        );

        let s = s_.set_scope_access(acc);
        let ns = s.name_space(acc).clone();
        self.modify_current_scope(|cur| merge_scope(cur, s).recompute_name_parts());
        self.recompute_inverse_scope();

        // Andreas, 2018-06-03, issue #3057.
        if dir.public_open.is_some() {
            self.check_for_clashes()?;
        }

        // Andreas, 2014-09-03, issue #1266: shadow local variables by
        // imported definitions.
        self.scope.update_locals(|vs| {
            vs.into_iter()
                .map(|(c, x)| match ns.names.get(&c) {
                    None => (c, x),
                    Some(ys) => {
                        let y = x.shadow_local(ys.clone());
                        (c, y)
                    }
                })
                .collect()
        });

        Ok(adir)
    }

    /// The `checkForClashes` of `openModule`: after an `open public`, no
    /// concrete name may be exported twice.
    fn check_for_clashes(&mut self) -> ScopeResult<()> {
        let exported = self.current_scope().restrict_private().all_things_in_scope();
        for (x, qs) in exported.names.iter() {
            if qs.len() < 2 {
                continue;
            }
            let ks: Vec<KindOfName> = qs.iter().map(|q| q.kind).collect();
            let benign = ks
                .iter()
                .all(|k| crate::scope::base::is_con_name(*k).is_some())
                || ks.iter().all(|k| *k == KindOfName::FldName)
                || ks.iter().all(|k| *k == KindOfName::PatternSynName);
            if !benign {
                return Err(ScopeError::ClashingDefinition(
                    CQName::QName(x.clone()),
                    Box::new(ClashingWith::AbstractName(Box::new(qs.head().clone()))),
                ));
            }
        }
        for (_, ms) in exported.modules.iter() {
            if ms.len() >= 2 {
                let v: Vec<&AbstractModule> = ms.iter().collect();
                let n = v.len();
                return Err(ScopeError::ClashingModule(
                    v[n - 2].name.clone(),
                    v[n - 1].name.clone(),
                ));
            }
        }
        Ok(())
    }

    /// `bindRecordConstructorPseudoName`: bind `constructor` in the scope of
    /// a record module, so that `R.constructor` resolves.
    ///
    /// `constructor` is a keyword, so it can never be *parsed* as an
    /// unqualified name; that is why this needs no special treatment when
    /// resolving `R.constructor`, and why the inverse scope is recomputed
    /// rather than extended (the unqualified rendering must not be
    /// registered).
    pub fn bind_record_constructor_pseudo_name(
        &mut self,
        m: &ModuleName,
        kind: KindOfName,
        y: QName,
    ) {
        self.modify_named_scope(m, |s| {
            s.add_name_to_scope(
                NameSpaceId::PublicNS,
                record_constructor_pseudo_name(),
                AbstractName {
                    name: y,
                    kind,
                    lineage: WhyInScope::Defined,
                    metadata: NameMetadata::default(),
                },
            )
        });
        self.recompute_inverse_scope();
    }

    /// `stripNoNames`: delete every `_`-named entry from the names and
    /// modules of every scope.
    ///
    /// This is what lets a file contain more than one anonymous module
    /// application (`open M args`, which desugars to `module _ = M args`):
    /// each one binds `_`, and this removes the previous binding so that the
    /// next `checkForModuleClash` sees nothing.
    pub fn strip_no_names(&mut self) {
        let ms: Vec<ModuleName> = self.scope.modules.keys().cloned().collect();
        for m in ms {
            self.modify_named_scope(&m, |s| {
                s.map_scope_(
                    |names| names.into_iter().filter(|(x, _)| !x.is_no_name()).collect(),
                    |mods| mods.into_iter().filter(|(x, _)| !x.is_no_name()).collect(),
                    |is| is,
                )
            });
        }
        self.recompute_inverse_scope();
    }

    /// `copyScope`: create a new scope with the given name from an old scope.
    ///
    /// Every public name of the old scope is given a fresh [`NameId`] under the
    /// new module, and the renamings are returned as a
    /// [`crate::abstract_syntax::ScopeCopyInfo`] so that the type checker can relate
    /// the copies to their originals.
    pub fn copy_scope(
        &mut self,
        oldc: &CQName,
        new0: ModuleName,
        s: Scope,
    ) -> (Scope, ScopeCopyInfo) {
        let mut memo = ScopeMemo::default();
        let s = drop_record_constructor_pseudo_name(s);
        let s = self.copy_scope_go(&new0, &new0, s, &mut memo);
        let oldc = oldc.clone();
        let s = s.in_scope_because(move |w| WhyInScope::Applied(oldc.clone(), Box::new(w)));
        (s, memo.into_scope_copy_info())
    }

    /// `copy` of `copyScope`.
    fn copy_scope_go(
        &mut self,
        new0: &ModuleName,
        new: &ModuleName,
        s: Scope,
        memo: &mut ScopeMemo,
    ) -> Scope {
        let s0 = self.named_scope(new);
        let old = s.name.clone();
        let rnew = new.range();
        let new_ = new.clone().kill_range();

        // Delete private names, then copy names and modules.  The `inScope`
        // sets and name parts are recomputed rather than copied.
        let mut s = s.set_name_space(NameSpaceId::PrivateNS, NameSpace::empty());
        for nsid in NameSpaceId::ALL {
            let ns = std::mem::take(&mut s.name_spaces[nsid.index()]);
            let mut names = NamesInScope::new();
            for (x, ds) in ns.names {
                let mut out = Vec::with_capacity(ds.len());
                for d in ds {
                    // Pattern synonyms are simply aliased, not renamed.
                    if d.kind == KindOfName::PatternSynName {
                        out.push(d);
                        continue;
                    }
                    let y = self.copy_scope_ren_name_for(
                        new0, &old, &new_, &rnew, &x, &d.name, memo,
                    );
                    out.push(AbstractName { name: y, ..d });
                }
                names.insert(
                    x,
                    List1::from_vec(out).expect("a non-empty list stays non-empty"),
                );
            }
            let mut modules = ModulesInScope::new();
            for (x, ms) in ns.modules {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    let y = self.copy_scope_ren_mod(new0, &old, &new_, true, &m.name, memo);
                    out.push(AbstractModule { name: y, ..m });
                }
                modules.insert(
                    x,
                    List1::from_vec(out).expect("a non-empty list stays non-empty"),
                );
            }
            s.name_spaces[nsid.index()] = NameSpace {
                names,
                modules,
                ..ns_empty()
            };
        }
        let s = s.recompute_in_scope_sets().recompute_name_parts();
        // Fix name and parent.
        Scope {
            name: s0.name,
            parents: s0.parents,
            ..s
        }
    }

    /// `renNameFor` of `copyScope`.
    ///
    /// The pseudo-name `constructor` bound in a record module is only an alias
    /// for the record constructor; reuse the existing copy rather than making a
    /// second one.
    #[allow(clippy::too_many_arguments)]
    fn copy_scope_ren_name_for(
        &mut self,
        new0: &ModuleName,
        old: &ModuleName,
        new_: &ModuleName,
        rnew: &Range,
        x: &CName,
        y: &QName,
        memo: &mut ScopeMemo,
    ) -> QName {
        if *x == record_constructor_pseudo_name() {
            if let Some(ys) = memo.names.get(y) {
                return ys.head().clone();
            }
        }
        self.copy_scope_ren_name(new0, old, new_, rnew, y, memo)
    }

    /// `renName` of `copyScope`: change a binding `M.x -> old.M'.y` to
    /// `M.x -> new.M'.y`.
    fn copy_scope_ren_name(
        &mut self,
        new0: &ModuleName,
        old: &ModuleName,
        new_: &ModuleName,
        rnew: &Range,
        x: &QName,
        memo: &mut ScopeMemo,
    ) -> QName {
        // Issue #1985: a re-exported name cannot use `new'` as its module,
        // since that has the wrong telescope; copy it to a fresh module
        // instead.  Do not copy recursively here — we only know that the
        // current name `x` should be copied.
        let m = if x.is_in_module(old) {
            new_.clone()
        } else {
            self.copy_scope_ren_mod(new0, old, new_, false, &x.module_name, memo)
        };
        // Issue #1619: names copied by a module macro get the new module
        // name's range as their declaration range.
        let y = QName::new(m, self.refresh_name(&x.name)).set_range(rnew.clone());
        memo.names
            .entry(x.clone())
            .and_modify(|ys| ys.push(y.clone()))
            .or_insert_with(|| List1::singleton(y.clone()));
        y
    }

    /// `renMod'` of `copyScope`.
    fn copy_scope_ren_mod(
        &mut self,
        new0: &ModuleName,
        old: &ModuleName,
        new_: &ModuleName,
        rec: bool,
        x: &ModuleName,
        memo: &mut ScopeMemo,
    ) -> ModuleName {
        // Issue #1607: if we have already copied this module, return the copy.
        match memo.modules.get(x) {
            Some((y, false)) if rec => {
                let y = y.clone();
                memo.modules.insert(x.clone(), (y.clone(), true));
                self.copy_scope_copy_rec(new0, x, &y, memo);
                return y;
            }
            Some((y, _)) => return y.clone(),
            None => {}
        }
        // Issue #1985: a re-exported module is put at the top level, so that
        // all names `M.f` share the argument telescope of `M`.
        let new_m: &[Name] = if x.is_lt_child_module_of(old) {
            new_.to_list()
        } else {
            new0.to_list()
        };
        let Some(last) = x.to_list().last() else {
            return x.clone();
        };
        let mut v = new_m.to_vec();
        v.push(self.refresh_name(last));
        let y = ModuleName::from_list(v);
        // Issue #1597: do not copy a module over itself, that would just empty
        // it of its contents.
        if *x == y {
            return x.clone();
        }
        memo.modules.insert(x.clone(), (y.clone(), rec));
        self.create_module(None, y.clone());
        // The contents of included modules are copied recursively.
        if rec {
            self.copy_scope_copy_rec(new0, x, &y, memo);
        }
        y
    }

    /// `copyRec` of `copyScope`.
    fn copy_scope_copy_rec(
        &mut self,
        new0: &ModuleName,
        x: &ModuleName,
        y: &ModuleName,
        memo: &mut ScopeMemo,
    ) {
        let s0 = self.named_scope(x);
        let s = self.with_current_module(y.clone(), |sm| sm.copy_scope_go(new0, y, s0, memo));
        self.modify_named_scope(y, |_| s);
    }

    /// `refresh` of `copyScope`: the same name with a fresh [`NameId`].
    fn refresh_name(&mut self, x: &Name) -> Name {
        let mut y = x.clone();
        y.id = self.fresh_name_id();
        y
    }

    /* -- annotations ------------------------------------------------------ */

    /// `annotateDecls`: wrap a non-empty declaration list in a `ScopedDecl`
    /// recording the scope it was checked in.
    pub fn annotate_decls(
        &self,
        ds: Vec<crate::abstract_syntax::Declaration>,
    ) -> Option<crate::abstract_syntax::Declaration> {
        List1::from_vec(ds).map(|ds| {
            crate::abstract_syntax::Declaration::ScopedDecl(Box::new(
                crate::abstract_syntax::decl::ScopedDecl {
                    scope: self.scope.clone(),
                    decls: ds,
                },
            ))
        })
    }

    /// `annotateExpr`.
    pub fn annotate_expr(
        &self,
        e: crate::abstract_syntax::Expr,
    ) -> crate::abstract_syntax::Expr {
        crate::abstract_syntax::Expr::ScopedExpr(Box::new(
            crate::abstract_syntax::expr::ScopedExpr {
                scope: self.scope.clone(),
                expr: e,
            },
        ))
    }
}

/// `instance MonadFixityError ScopeM`.
impl MonadFixityError for ScopeM<'_> {
    type Error = ScopeError;

    fn throw_multiple_fixity_decls(
        &mut self,
        ds: List1<(CName, [Fixity_; 2])>,
    ) -> ScopeError {
        ScopeError::FixityError(Box::new(
            crate::concrete::fixity::FixityError::MultipleFixityDecls(ds),
        ))
    }
    fn throw_multiple_polarity_pragmas(&mut self, xs: List1<CName>) -> ScopeError {
        ScopeError::FixityError(Box::new(
            crate::concrete::fixity::FixityError::MultiplePolarityPragmas(xs),
        ))
    }
    fn warn_unknown_names_in_fixity_decl(&mut self, xs: Set1<CName>) {
        self.warn(ScopeWarning::Fixity(Box::new(
            crate::concrete::fixity::FixityWarning::UnknownNamesInFixityDecl(xs),
        )));
    }
    fn warn_unknown_names_in_polarity_pragmas(&mut self, xs: Set1<CName>) {
        self.warn(ScopeWarning::Fixity(Box::new(
            crate::concrete::fixity::FixityWarning::UnknownNamesInPolarityPragmas(xs),
        )));
    }
    fn warn_unknown_fixity_in_mixfix_decl(&mut self, xs: Set1<CName>) {
        self.warn(ScopeWarning::Fixity(Box::new(
            crate::concrete::fixity::FixityWarning::UnknownFixityInMixfixDecl(xs),
        )));
    }
    fn warn_polarity_pragmas_but_not_postulates(&mut self, xs: Set1<CName>) {
        self.warn(ScopeWarning::Fixity(Box::new(
            crate::concrete::fixity::FixityWarning::PolarityPragmasButNotPostulates(xs),
        )));
    }
    fn warn_empty_polarity_pragma(&mut self, r: Range) {
        self.warn(ScopeWarning::Fixity(Box::new(
            crate::concrete::fixity::FixityWarning::EmptyPolarityPragma(r),
        )));
    }
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

/// `Agda.Utils.AssocList.insert`: replace the value for `k`, or push it to the
/// front if it is not there.
fn assoc_insert<V>(mut xs: Vec<(CName, V)>, k: CName, v: V) -> Vec<(CName, V)> {
    if let Some(slot) = xs.iter_mut().find(|(c, _)| c == &k) {
        slot.1 = v;
        xs
    } else {
        let mut ys = Vec::with_capacity(xs.len() + 1);
        ys.push((k, v));
        ys.append(&mut xs);
        ys
    }
}

/// `pushPrecedence`.
fn push_precedence(mut stack: PrecedenceStack, p: Precedence) -> PrecedenceStack {
    stack.push(p);
    stack
}

/// The unqualified name of `x` with its suffix still attached.
///
/// `tryResolveName` calls this `unqualify x`; the suffixed lookup needs it
/// because the `AbstractName` it finds is the *base* name and has to be
/// relabelled with what the user actually wrote.
fn base_name_of(x: &CQName) -> CName {
    x.unqualify()
}

/// `(C.lensQNameName . nameSuffix) (,Nothing) x`: split the trailing suffix
/// off the last component of a qualified name.
///
/// Returns the name with the suffix removed, and the suffix.
fn strip_suffix(x: &CQName) -> Option<(CQName, CSuffix)> {
    let last = x.unqualify().set_range(crate::position::Range::None);
    // A no-name has no suffix.  Upstream `nameSuffix` gives `Nothing` for the
    // `NoName` constructor and `__IMPOSSIBLE__` for a `Name` whose parts are a
    // lone `Hole`; the parser here can produce either spelling of `_` (see
    // `IsNoName for Name`, which accepts `[Hole]`), and `Name::suffix` panics
    // on the second.  `_` never carries a suffix either way, so rule both out
    // before asking.  Without this, `pattern S _ = Set` (`Fail/Issue8580`)
    // aborts instead of reporting the unused parameter.
    if last.is_no_name() {
        return None;
    }
    let s = last.suffix()?;
    let mut base = x.clone();
    *base.name_mut() = last.clone().set_suffix(None);
    Some((base, s))
}

/// `ScopeMemo`: what [`ScopeM::copy_scope`] has copied so far.
#[derive(Debug, Default)]
struct ScopeMemo {
    /// `memoNames`.
    names: BTreeMap<QName, List1<QName>>,
    /// `memoModules`.  The flag records whether the module was copied
    /// *recursively*: re-exported modules (issue #1985) are created without
    /// their contents, and may have to be filled in later.
    modules: BTreeMap<ModuleName, (ModuleName, bool)>,
}

impl ScopeMemo {
    /// `memoToScopeInfo`.
    fn into_scope_copy_info(self) -> ScopeCopyInfo {
        ScopeCopyInfo {
            names: self.names,
            modules: self
                .modules
                .into_iter()
                .map(|(k, (v, _))| (k, List1::singleton(v)))
                .collect(),
        }
    }
}

/// `emptyNameSpace`, spelled out so that [`ScopeM::copy_scope_go`] can use
/// functional-record-update syntax.
fn ns_empty() -> NameSpace {
    NameSpace::empty()
}

/// `dropRecordConstructorPseudoName`: remove the `constructor` alias from a
/// record module's scope, so that `open R` does not export it.
fn drop_record_constructor_pseudo_name(s: Scope) -> Scope {
    if s.datatype_module != Some(crate::scope::base::DataOrRecordModule::IsRecordModule) {
        return s;
    }
    let x = record_constructor_pseudo_name();
    s.map_scope_(
        |names| names.into_iter().filter(|(y, _)| y != &x).collect(),
        |mods| mods,
        |is| is,
    )
    .recompute_in_scope_sets()
}

/// `recordConstructorPseudoName`.
///
/// `constructor` is a keyword, so this name can never be written unqualified.
pub fn record_constructor_pseudo_name() -> CName {
    crate::concrete::name::simple_name("constructor")
}

/// `isRecordConstructor`: is `x` of the form `R.constructor`?
fn is_record_constructor(x: &CQName) -> Option<CQName> {
    let mut parts: Vec<CName> = x.qname_parts().into_vec();
    let last = parts.pop()?;
    if last != record_constructor_pseudo_name() {
        return None;
    }
    let (head, rest) = parts.split_first()?;
    Some(rest.iter().fold(CQName::QName(head.clone()), |q, x| q.qualify(x.clone())))
}

/// `OpenKind`: which kind of `open` is being scope-checked?
///
/// `let open M` may not bring generalizable variables into scope; a top-level
/// `open M` may.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenKind {
    /// `open M` at the top level of a module.
    TopOpenModule,
    /// `let open M in e`.
    LetOpenModule,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::Null;
    use crate::concrete::name::simple_name;

    fn m<'a>(imports: &'a mut NoImports) -> ScopeM<'a> {
        let mut sm = ScopeM::new(imports);
        // The root module must exist before anything can be bound in it.
        sm.scope.modules.insert(ModuleName::none(), Scope::empty());
        sm
    }

    /// `optImportSorts = collapseDefault . _optImportSorts &&
    /// optLoadPrimitives` (`Interaction/Options/Base.hs:432`), all four rows.
    ///
    /// The conjunction is why the two fields exist separately. Folding
    /// `--no-load-primitives` into `import_sorts` at the point the option word
    /// is read would let a later `--import-sorts` in the same pragma undo it,
    /// which upstream cannot do: it evaluates the `&&` at the accessor, after
    /// both fields have settled.
    #[test]
    fn opt_import_sorts_is_the_conjunction_of_both_fields() {
        for (import_sorts, load_primitives, want) in [
            (true, true, true),
            (true, false, false),
            (false, true, false),
            (false, false, false),
        ] {
            let o = ScopeOptions {
                import_sorts,
                load_primitives,
                ..Default::default()
            };
            assert_eq!(
                o.opt_import_sorts(),
                want,
                "import_sorts={import_sorts} load_primitives={load_primitives}"
            );
        }
    }

    /// The defaults are `agda`'s: both on, so every file gets the implicit
    /// `open import Agda.Primitive using (Set)`.
    #[test]
    fn the_primitives_are_loaded_by_default() {
        assert!(ScopeOptions::default().opt_import_sorts());
    }

    #[test]
    fn a_fresh_abstract_name_keeps_the_concrete_one_and_its_range() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("foo");
        let y = sm.fresh_abstract_name_(x.clone());
        assert_eq!(y.concrete, x);
        assert_eq!(y.range(), x.range());
    }

    #[test]
    fn fresh_abstract_names_are_distinct() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let a = sm.fresh_abstract_name_(simple_name("x"));
        let b = sm.fresh_abstract_name_(simple_name("x"));
        assert_ne!(a.id, b.id);
    }

    #[test]
    fn a_bound_variable_resolves_to_itself() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("x");
        let y = sm.fresh_abstract_name_(x.clone());
        sm.bind_variable(BindingSource::LambdaBound, x.clone(), y.clone());
        let r = sm
            .resolve_name(&CQName::QName(x))
            .expect("resolves");
        match r {
            ResolvedName::VarName { var, .. } => assert_eq!(var.id, y.id),
            other => panic!("expected a variable, got {other}"),
        }
    }

    #[test]
    fn an_unbound_name_is_unknown_rather_than_an_error() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        assert!(matches!(
            sm.resolve_name(&CQName::QName(simple_name("nope"))),
            Ok(ResolvedName::UnknownName)
        ));
    }

    #[test]
    fn a_bound_name_resolves_to_a_defined_name() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("f");
        let q = sm.fresh_abstract_qname_(x.clone());
        sm.bind_name(Access::PublicAccess, KindOfName::FunName, x.clone(), q.clone())
            .expect("binds");
        match sm.resolve_name(&CQName::QName(x)).unwrap() {
            ResolvedName::DefinedName(_, d, _) => assert_eq!(d.name, q),
            other => panic!("expected a defined name, got {other}"),
        }
    }

    #[test]
    fn binding_the_same_name_twice_clashes() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("f");
        let q1 = sm.fresh_abstract_qname_(x.clone());
        let q2 = sm.fresh_abstract_qname_(x.clone());
        sm.bind_name(Access::PublicAccess, KindOfName::FunName, x.clone(), q1)
            .expect("first binding succeeds");
        assert!(matches!(
            sm.bind_name(Access::PublicAccess, KindOfName::FunName, x, q2),
            Err(ScopeError::ClashingDefinition(..))
        ));
    }

    #[test]
    fn two_constructors_of_the_same_name_are_not_a_clash() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("c");
        let q1 = sm.fresh_abstract_qname_(x.clone());
        let q2 = sm.fresh_abstract_qname_(x.clone());
        sm.bind_name(Access::PublicAccess, KindOfName::ConName, x.clone(), q1)
            .expect("first");
        sm.bind_name(Access::PublicAccess, KindOfName::ConName, x.clone(), q2)
            .expect("second: constructors may be overloaded");
        match sm.resolve_name(&CQName::QName(x)).unwrap() {
            ResolvedName::ConstructorName(_, ds) => assert_eq!(ds.len(), 2),
            other => panic!("expected an overloaded constructor, got {other}"),
        }
    }

    #[test]
    fn a_local_variable_shadows_a_definition() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("x");
        let q = sm.fresh_abstract_qname_(x.clone());
        sm.bind_name(Access::PublicAccess, KindOfName::FunName, x.clone(), q)
            .expect("binds");
        let y = sm.fresh_abstract_name_(x.clone());
        sm.bind_variable(BindingSource::LambdaBound, x.clone(), y);
        assert!(matches!(
            sm.resolve_name(&CQName::QName(x)).unwrap(),
            ResolvedName::VarName { .. }
        ));
    }

    #[test]
    fn with_local_vars_restores_the_old_ones() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("x");
        assert!(sm.local_vars().is_empty());
        sm.with_local_vars(|sm| {
            let y = sm.fresh_abstract_name_(x.clone());
            sm.bind_variable(BindingSource::LambdaBound, x.clone(), y);
            assert_eq!(sm.local_vars().len(), 1);
        });
        assert!(sm.local_vars().is_empty());
    }

    #[test]
    fn vars_to_bind_are_bound_all_at_once() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        for s in ["x", "y"] {
            let c = simple_name(s);
            let a = sm.fresh_abstract_name_(c.clone());
            sm.add_var_to_bind(c, LocalVar::new(a, BindingSource::PatternBound(crate::common::Hiding::NotHidden)));
            // Not visible yet.
            assert!(matches!(
                sm.resolve_name(&CQName::QName(simple_name(s))).unwrap(),
                ResolvedName::UnknownName
            ));
        }
        sm.bind_vars_to_bind();
        assert_eq!(sm.local_vars().len(), 2);
        assert!(sm.vars_to_bind().is_empty());
    }

    #[test]
    fn create_module_records_its_parents() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("M");
        let root = sm.current_module();
        let mm = sm.fresh_qmodule(&root, x);
        sm.create_module(None, mm.clone());
        assert_eq!(sm.named_scope(&mm).parents, vec![root]);
    }

    #[test]
    fn creating_a_module_twice_does_not_erase_it() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let root = sm.current_module();
        let mm = sm.fresh_qmodule(&root, simple_name("M"));
        sm.create_module(None, mm.clone());
        sm.with_current_module(mm.clone(), |sm| {
            let x = simple_name("f");
            let q = sm.fresh_abstract_qname_(x.clone());
            sm.bind_name(Access::PublicAccess, KindOfName::FunName, x, q)
                .expect("binds");
        });
        assert_eq!(sm.named_scope(&mm).all_things_in_scope().names.len(), 1);
        sm.create_module(None, mm.clone());
        assert_eq!(
            sm.named_scope(&mm).all_things_in_scope().names.len(),
            1,
            "issue #3933: re-creating a module keeps its contents"
        );
    }

    #[test]
    fn open_brings_a_modules_names_into_scope() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let root = sm.current_module();
        let cm = CQName::QName(simple_name("M"));
        let mm = sm.fresh_qmodule(&root, simple_name("M"));
        sm.create_module(None, mm.clone());
        sm.with_current_module(mm.clone(), |sm| {
            let x = simple_name("f");
            let q = sm.fresh_abstract_qname_(x.clone());
            sm.bind_name(Access::PublicAccess, KindOfName::FunName, x, q)
                .expect("binds");
        });
        sm.bind_module(Access::PublicAccess, simple_name("M"), mm);

        assert!(matches!(
            sm.resolve_name(&CQName::QName(simple_name("f"))).unwrap(),
            ResolvedName::UnknownName
        ));
        sm.open_module_(
            KwRange::empty(),
            OpenKind::TopOpenModule,
            &cm,
            &crate::common::default_import_dir(),
        )
        .expect("opens");
        assert!(matches!(
            sm.resolve_name(&CQName::QName(simple_name("f"))).unwrap(),
            ResolvedName::DefinedName(..)
        ));
    }

    #[test]
    fn opening_a_module_that_is_not_in_scope_is_an_error() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        assert!(matches!(
            sm.open_module_(
                KwRange::empty(),
                OpenKind::TopOpenModule,
                &CQName::QName(simple_name("Nope")),
                &crate::common::default_import_dir(),
            ),
            Err(ScopeError::NoSuchModule(_))
        ));
    }

    #[test]
    fn shadowing_in_a_telescope_warns_only_when_asked() {
        let mut i = NoImports;
        let mut sm = m(&mut i);
        let x = simple_name("x");
        let old = sm.local_vars();
        let a = sm.fresh_abstract_name_(x.clone());
        sm.bind_variable(BindingSource::LambdaBound, x.clone(), a);
        // `bind_variable` replaces, so build the duplicate list by hand: two
        // entries for the same concrete name, as a telescope `(x x : A)` gives.
        let b = sm.fresh_abstract_name_(x.clone());
        sm.scope.locals.insert(0, (x.clone(), LocalVar::new(b, BindingSource::LambdaBound)));
        let new = sm.local_vars();

        sm.check_no_shadowing(&old, &new);
        assert!(sm.warnings.is_empty(), "the warning is off by default");

        sm.options.warn_shadowing_in_telescope = true;
        sm.check_no_shadowing(&old, &new);
        assert!(matches!(
            sm.warnings.as_slice(),
            [ScopeWarning::ShadowingInTelescope(_)]
        ));
    }
}
