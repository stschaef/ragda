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
use crate::builtin::BuiltinId;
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
    /// `NotInScope`, with its body `prettyWarning (NotInScopeW x)`
    /// (`Errors.hs:914`, `Pretty/Warning.hs:673`) rendered at the raise point:
    /// the "did you mean" list reads the scope the error was thrown in
    /// (`TypeError`'s closure).  `None` only where no scope was at hand.
    NotInScope(CQName, Option<Box<str>>),
    /// `NoSuchModule`, with the hint its message ends in
    /// ([`no_such_module_hint`]).
    NoSuchModule(CQName, &'static str),
    /// `InvalidPun`: a hidden-argument pun `{x}` whose `x` resolves to a
    /// constructor or pattern synonym (`ConcreteToAbstract.hs:3833-3872`).
    InvalidPun(ConstructorOrPatternSynonym, CQName),
    /// `AmbiguousName`.
    AmbiguousName(CQName, Box<AmbiguousNameReason>),
    /// `AmbiguousModule`.
    AmbiguousModule(CQName, List1<ModuleName>),
    /// `ConstructorNameOfNonRecord`.
    ///
    /// The range is the name looked up: `resolveName'` raises it under
    /// `setCurrentRange x`.
    ConstructorNameOfNonRecord(Range, Box<ResolvedName>),
    /// `ClashingDefinition`, and the range it is reported at: upstream's
    /// `typeError` reads `envRange`, which [`ScopeM::error_range`] mirrors.
    ClashingDefinition(Range, CQName, Box<ClashingWith>),
    /// `ClashingModule`.
    /// The range is `envRange` at the `typeError` ([`ScopeM::error_range`]).
    ClashingModule(Range, ModuleName, ModuleName),
    /// `ShadowedModule x ms`, with what `prettyShadowedModule` reads off the
    /// scope at the raise point (see [`ShadowedPrevious`]).
    ShadowedModule(CName, Box<ShadowedPrevious>),
    /// `NeedOptionCopatterns` (`ConcreteToAbstract.hs:3667-3669`): a
    /// copattern left-hand side under `--no-copatterns`.
    NeedOptionCopatterns(Range),
    /// `QualifiedLocalModule`.
    QualifiedLocalModule(Range),
    /// `MissingTypeSignature` for a function.
    MissingTypeSignature(Range),
    /// `MissingTypeSignature (MissingDataSignature x)` (`is_record = false`)
    /// or `(MissingRecordSignature x)` (`true`): a `data`/`record` definition
    /// whose name is not a signature declared before it
    /// (`ConcreteToAbstract.hs:2561`).
    MissingDataOrRecSignature(Range, bool, CName),
    /// `CopatternHeadNotProjection x`: the head of a copattern resolves, but
    /// not to a field (`ConcreteToAbstract.hs:3777`).
    ///
    /// The range is `envRange`: the left-hand side (`ScopeCheckLHS`).
    CopatternHeadNotProjection(Range, CQName),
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
    OperatorError(Range, Box<crate::concrete::operators::OperatorError>, Option<Box<str>>),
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
    ///
    /// The range is upstream's `envRange` at the `typeError`.
    RepeatedVariablesInPattern(Range, List1<CName>),
    /// `NotAllowedInDotPatterns`.
    NotAllowedInDotPatterns(Range, NotAllowedInDotPatterns),
    /// `InvalidPattern`: this concrete pattern is not a pattern at all.
    InvalidPattern(Range, Box<crate::concrete::Pattern>),
    /// `InvalidDottedExpression`: `.e` outside a postfix-projection position.
    InvalidDottedExpression(Range),
    /// `IllegalHidingInPostfixProjection`: `e {.p}` or `e ⦃ .p ⦄`.
    IllegalHidingInPostfixProjection(Range, Box<crate::concrete::Expr>),
    /// `SyntaxError String` (`Monad/Base.hs:7115`, `syntaxError`): concrete
    /// syntax the parser lets through and the scope checker rejects.
    SyntaxError(Range, &'static str),
    /// `NotAnExpression C.Expr` (`ConcreteToAbstract.hs:127`): `x@p` or `()`
    /// where an expression is expected.
    NotAnExpression(Range),
    /// `IllformedProjectionPatternConcrete C.Pattern`
    /// (`ConcreteToAbstract.hs:3773`).
    IllformedProjectionPatternConcrete(Range),
    /// `BothWithAndRHS` (`ConcreteToAbstract.hs:3605`, issue #7760): a clause
    /// with both `with` expressions and a right-hand side.
    BothWithAndRHS(Range),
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
    /// The range is the `envRange` it is raised in: the declaration.
    UnboundVariablesInPatternSynonym(Range, List1<Name>),
    /// `expandPatternSynonyms` failed while scope-checking a pattern synonym
    /// definition (`ConcreteToAbstract.hs:2239`): one of
    /// `BadArgumentsToPatternSynonym`, `TooFewArgumentsToPatternSynonym` or
    /// `CannotResolveAmbiguousPatternSynonym`.  Upstream raises these as
    /// `TypeError`s from `TCM`, which is what the scope checker runs in.
    PatternSynonymExpansion(Range, crate::abstract_syntax::pattern_synonyms::PatSynError),

    /// `DuplicateConstructors`: two constructors of one data type share a name.
    /// The range is `setCurrentRange bad`: every occurrence of a
    /// duplicated name.
    DuplicateConstructors(Range, List1<CName>),
    /// `DuplicateFields`: two fields of one record share a name.
    /// The range is `setCurrentRange bad`, as for `DuplicateConstructors`.
    DuplicateFields(Range, List1<CName>),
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
    /// The third field is what upstream's body says the argument is (the
    /// words after "but here the argument is") where it depends on the
    /// argument and was worked out at the raise site; `None` there leaves the
    /// body unprinted.
    CannotQuote(Range, crate::abstract_syntax::CannotQuote, Option<Box<str>>),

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

    /// `IdiomBracketError`: idiom brackets that cannot be desugared
    /// (`Agda.Syntax.IdiomBrackets`): an operator they need is not in scope,
    /// or an argument inside them is hidden, a section, or a binder.  An
    /// error Agda itself raises, so not [`ScopeError::Unsupported`].
    IdiomBracketError(Range, String),

    /// `NoBindingForBuiltin`: a negative literal with `BUILTIN FROMNEG`
    /// unbound (`ConcreteToAbstract.hs:882`, `primFromNeg`).
    NoBindingForBuiltin(Range, BuiltinId),

    /// `FileNotFound m dirs` (`FindFile.hs:124`), raised by `findFile` from
    /// inside `scopeCheckImport`, with its body (`Errors.hs:755`) rendered
    /// by the import resolver, which is what knows upstream's include
    /// directories.  Only a resolver that can vouch for both the verdict and
    /// the directory list raises it; see `agda-cli`'s `crate::imports`.
    FileNotFound(Range, Box<str>),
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

/// The "Previous definition" half of `ShadowedModule`'s message.
///
/// `prettyShadowedModule` (`TypeChecking/Errors.hs:1815`) computes it from
/// `getScope` when the error is printed, i.e. under the scope the error was
/// raised in; it is computed at the raise point here, where that scope is at
/// hand (`concrete_to_abstract::check_for_module_clash`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShadowedPrevious {
    /// The modules `x` already points to (`ms`).
    pub modules: List1<ModuleName>,
    /// `r`: where the previous definition is.
    pub range: Range,
    /// `help m`: `isDatatypeModule` of the module `r` belongs to.
    pub data_or_record: Option<crate::scope::base::DataOrRecordModule>,
}

/// One entry of [`ScopeM::unresolved_imports`]: the module an `import` named
/// and the range `scopeCheckImport r` ran under (`setCurrentRange r`,
/// `ConcreteToAbstract.hs:2606`).  That `r` is upstream's `envRange` when
/// `findFile` or `checkModuleName` raise `FileNotFound`,
/// `AmbiguousTopLevelModuleName`, `ModuleNameUnexpected`, …: the whole
/// statement (`getRange (doOpen, kwR, m, asClause, dir)`), or `import M`
/// alone for an import with module arguments (`impStm`, `:2131`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnresolvedImport {
    /// `M`, as written.
    pub name: CQName,
    /// The range of the import statement.
    pub range: Range,
}

impl std::fmt::Display for UnresolvedImport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.name.fmt(f)
    }
}

impl HasRange for UnresolvedImport {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

/// What a `ClashingDefinition` clashed with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClashingWith {
    /// `ClashingAbstractName`.
    AbstractName(Box<AbstractName>),
    /// `ClashingQName`.
    QName(Box<QName>),
    /// A clash upstream raises with a `Just suggestion` (#4435,
    /// `scopeCheckDataOrRecSig`): its "Perhaps you meant to write" hint is
    /// not rendered.
    Suggested(Box<ClashingWith>),
}

/// `clashingWith y`, the words after "Multiple definitions of x.":
///
/// ```haskell
/// ClashingAbstractName y ->
///   pwords "Previous definition" ++ [explainWhyInScope $ whyInScopeDataFromAbstractName x y]
/// ClashingQName y ->
///   pwords "Previous definition at" ++ [prettyTCM $ nameBindingSite y]
/// ```
///
/// `None` when it cannot be printed as upstream prints it.
fn clashing_with_doc(x: &CQName, w: &ClashingWith) -> Option<Vec<crate::common::pretty::Doc>> {
    use crate::common::pretty::pwords;
    // `prettyTCM r` of a range: `None` for one whose file is not known by
    // its path.
    let range = |r: &Range| -> Option<crate::common::pretty::Doc> {
        r.file().path()?;
        let s = r.to_string();
        (!s.is_empty()).then(|| crate::common::pretty::Pretty::pretty(r))
    };
    match w {
        ClashingWith::AbstractName(y) => {
            let mut ds = pwords("Previous definition");
            ds.push(explain_why_in_scope_name(x, y, &range)?);
            Some(ds)
        }
        ClashingWith::QName(y) => {
            let mut ds = pwords("Previous definition at");
            ds.push(range(&y.name.binding_site)?);
            Some(ds)
        }
        ClashingWith::Suggested(_) => None,
    }
}

/// `explainWhyInScope (whyInScopeDataFromAbstractName x y)`
/// (`Errors.hs:2181`): one name, no variable, no modules.
fn explain_why_in_scope_name(
    x: &CQName,
    a: &AbstractName,
    range: &dyn Fn(&Range) -> Option<crate::common::pretty::Doc>,
) -> Option<crate::common::pretty::Doc> {
    use crate::abstract_syntax::name::WhyInScope;
    use crate::common::pretty::{nest, sep, text, vcat};
    let kind = match a.kind {
        KindOfName::ConName => "constructor",
        KindOfName::CoConName => "coinductive constructor",
        KindOfName::FldName => "record field",
        KindOfName::PatternSynName => "pattern synonym",
        KindOfName::GeneralizeName => "generalizable variable",
        KindOfName::DisallowedGeneralizeName => "generalizable variable from let open",
        KindOfName::MacroName => "macro name",
        KindOfName::QuotableName => "quotable name",
        KindOfName::DataName => "data type",
        KindOfName::RecName => "record type",
        KindOfName::AxiomName => "postulate",
        KindOfName::PrimName => "primitive function",
        KindOfName::FunName | KindOfName::OtherDefName => "defined name",
    };
    // `pWhy (nameBindingSite a) (anameLineage a)`, each step a line above
    // the rest.
    let mut lines = Vec::new();
    let mut cur = &a.lineage;
    loop {
        match cur {
            WhyInScope::Defined => {
                lines.push(text("- its definition at").beside_sp(range(&a.name.name.binding_site)?));
                break;
            }
            // `pWhy r (Opened (C.QName x) w) | isNoName x = pWhy r w`.
            WhyInScope::Opened(CQName::QName(n), w) if n.is_no_name() => cur = w,
            WhyInScope::Opened(m, w) | WhyInScope::Applied(m, w) => {
                let what = if matches!(cur, WhyInScope::Opened(..)) {
                    "- the opening of"
                } else {
                    "- the application of"
                };
                lines.push(
                    text(what)
                        .beside_sp(text(m.to_string()))
                        .beside_sp(text("at"))
                        .beside_sp(range(&m.range())?),
                );
                cur = w;
            }
        }
    }
    let why = vcat(lines);
    let head = sep([
        text("* a").beside_sp(text(kind)).beside_sp(text(a.name.to_string())),
        nest(2, text("brought into scope by")),
    ]);
    Some(vcat([
        text(format!("{x} is in scope as")),
        nest(2, head.above(nest(2, why))),
    ]))
}

impl ScopeError {
    /// The ranges `extraErrorHighlighting` (`Highlighting/Generate.hs:400`)
    /// paints as dead code:
    ///
    /// ```haskell
    /// ClashingDefinition _ y _ -> return $ deadcodeHighlighting $ I.nameBindingSite $ clashingQName y
    /// ShadowedModule x ms      -> deadcodeHighlighting . snd <$> TCM.prettyShadowedModule x ms
    /// ```
    ///
    /// Empty for every other error.
    pub fn extra_error_ranges(&self) -> Vec<Range> {
        fn binding_site(w: &ClashingWith) -> Range {
            match w {
                ClashingWith::AbstractName(a) => a.name.name.binding_site.clone(),
                ClashingWith::QName(q) => q.name.binding_site.clone(),
                ClashingWith::Suggested(w) => binding_site(w),
            }
        }
        match self {
            ScopeError::ClashingDefinition(_, _, w) => vec![binding_site(w)],
            ScopeError::ShadowedModule(_, p) => vec![p.range.clone()],
            _ => Vec::new(),
        }
    }

    /// The range to report the error at.
    pub fn range(&self) -> Range {
        match self {
            ScopeError::NotInScope(q, _)
            | ScopeError::NoSuchModule(q, _)
            | ScopeError::InvalidPun(_, q)
            | ScopeError::AmbiguousName(q, _)
            | ScopeError::AmbiguousModule(q, _)
            => q.range(),
            ScopeError::CopatternHeadNotProjection(r, _) => r.clone(),
            ScopeError::ClashingDefinition(r, _, _) => r.clone(),
            ScopeError::ShadowedModule(x, _) => x.range(),
            ScopeError::ConstructorNameOfNonRecord(r, _) => r.clone(),
            ScopeError::ClashingModule(r, _, _) => r.clone(),
            ScopeError::NeedOptionCopatterns(r)
            | ScopeError::QualifiedLocalModule(r)
            | ScopeError::MissingTypeSignature(r)
            | ScopeError::MissingDataOrRecSignature(r, _, _)
            | ScopeError::DeclarationsAfterTopLevelModule(r)
            | ScopeError::IllegalDeclarationBeforeTopLevelModule(r)
            | ScopeError::IllegalLetInTelescope(r)
            | ScopeError::IllegalPatternInTelescope(r)
            | ScopeError::OperatorError(r, _, _)
            | ScopeError::BadImportDirective(r, _)
            | ScopeError::NotAllowedInDotPatterns(r, _)
            | ScopeError::InvalidPattern(r, _)
            | ScopeError::InvalidDottedExpression(r)
            | ScopeError::IllegalHidingInPostfixProjection(r, _)
            | ScopeError::SyntaxError(r, _)
            | ScopeError::NotAnExpression(r)
            | ScopeError::IllformedProjectionPatternConcrete(r)
            | ScopeError::BothWithAndRHS(r)
            | ScopeError::NotAValidLetExpression(r, _)
            | ScopeError::NotAValidLetBinding(r, _)
            | ScopeError::AsPatternInPatternSynonym(r)
            | ScopeError::DotPatternInPatternSynonym(r)
            | ScopeError::PatternSynonymExpansion(r, _)
            | ScopeError::PrivateRecordField(r)
            | ScopeError::NotValidBeforeField(r)
            | ScopeError::DefinitionInDifferentModule(r, _)
            | ScopeError::NamedWhereModuleUnderWith(r)
            | ScopeError::GeneralizeNotSupportedHere(r, _)
            | ScopeError::GeneralizedVarInLetOpenedModule(r, _)
            | ScopeError::DoNotationError(r, _)
            | ScopeError::IdiomBracketError(r, _)
            | ScopeError::CannotQuote(r, ..)
            | ScopeError::NoBindingForBuiltin(r, _)
            | ScopeError::FileNotFound(r, _)
            | ScopeError::Unsupported(r, _) => r.clone(),
            ScopeError::RepeatedVariablesInPattern(r, _)
            | ScopeError::DuplicateConstructors(r, _)
            | ScopeError::DuplicateFields(r, _)
            | ScopeError::UnboundVariablesInPatternSynonym(r, _) => r.clone(),
            ScopeError::UnusedVariableInPatternSynonym(x)
            | ScopeError::IllegalInstanceVariableInPatternSynonym(x)
            | ScopeError::PatternSynonymArgumentShadows(_, x, _) => x.range(),
            // `instance MonadFixityError ScopeM`: `setCurrentRange
            // (theNameRange f2)` of the first clash, and `setCurrentRange
            // (getRange x)` of the first name.
            ScopeError::FixityError(e) => match &**e {
                crate::concrete::fixity::FixityError::MultipleFixityDecls(ds) => {
                    ds.head().1[1].name_range.clone()
                }
                crate::concrete::fixity::FixityError::MultiplePolarityPragmas(xs) => {
                    xs.head().range()
                }
            },
            // `getRange (DeclarationException _ err) = getRange err`.
            ScopeError::NicifierError(e) => e.exception.range(),
        }
    }

    /// The `ErrorName` upstream renders in `--only-scope-checking` output.
    pub fn name(&self) -> &'static str {
        match self {
            ScopeError::NotInScope(..) => "NotInScope",
            ScopeError::NoSuchModule(..) => "NoSuchModule",
            ScopeError::InvalidPun(k, _) => match k {
                ConstructorOrPatternSynonym::IsConstructor => "InvalidPun.Constructor",
                ConstructorOrPatternSynonym::IsPatternSynonym => "InvalidPun.PatternSynonym",
            },
            ScopeError::AmbiguousName(..) => "AmbiguousName",
            ScopeError::AmbiguousModule(..) => "AmbiguousModule",
            ScopeError::CopatternHeadNotProjection(..) => "CopatternHeadNotProjection",
            ScopeError::ConstructorNameOfNonRecord(..) => "ConstructorNameOfNonRecord",
            ScopeError::ClashingDefinition(..) => "ClashingDefinition",
            ScopeError::ClashingModule(..) => "ClashingModule",
            ScopeError::ShadowedModule(..) => "ShadowedModule",
            ScopeError::NeedOptionCopatterns(_) => "NeedOptionCopatterns",
            ScopeError::QualifiedLocalModule(_) => "QualifiedLocalModule",
            ScopeError::MissingTypeSignature(_) => "MissingTypeSignature",
            ScopeError::MissingDataOrRecSignature(..) => "MissingTypeSignature",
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
            ScopeError::RepeatedVariablesInPattern(..) => "RepeatedVariablesInPattern",
            ScopeError::NotAllowedInDotPatterns(_, w) => w.error_name(),
            ScopeError::InvalidPattern(..) => "InvalidPattern",
            ScopeError::InvalidDottedExpression(_) => "InvalidDottedExpression",
            ScopeError::IllegalHidingInPostfixProjection(..) => "IllegalHidingInPostfixProjection",
            ScopeError::SyntaxError(..) => "SyntaxError",
            ScopeError::NotAnExpression(_) => "NotAnExpression",
            ScopeError::IllformedProjectionPatternConcrete(_) => "IllformedProjectionPatternConcrete",
            ScopeError::BothWithAndRHS(_) => "BothWithAndRHS",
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
            ScopeError::UnboundVariablesInPatternSynonym(..) => "UnboundVariablesInPatternSynonym",
            ScopeError::PatternSynonymExpansion(_, e) => e.error_name(),
            ScopeError::DuplicateConstructors(..) => "DuplicateConstructors",
            ScopeError::DuplicateFields(..) => "DuplicateFields",
            ScopeError::PrivateRecordField(_) => "PrivateRecordField",
            ScopeError::NotValidBeforeField(_) => "NotValidBeforeField",
            ScopeError::DefinitionInDifferentModule(..) => "DefinitionInDifferentModule",
            ScopeError::NamedWhereModuleUnderWith(_) => "NamedWhereModuleUnderWith",
            ScopeError::GeneralizeNotSupportedHere(..) => "GeneralizeNotSupportedHere",
            ScopeError::GeneralizedVarInLetOpenedModule(..) => "GeneralizedVarInLetOpenedModule",
            ScopeError::DoNotationError(..) => "DoNotationError",
            ScopeError::IdiomBracketError(..) => "IdiomBracketError",
            ScopeError::CannotQuote(_, w, _) => w.error_name(),
            ScopeError::NoBindingForBuiltin(..) => "NoBindingForBuiltin",
            ScopeError::FileNotFound(..) => "FileNotFound",
            ScopeError::Unsupported(..) => "Unsupported",
        }
    }
}

impl std::fmt::Display for ScopeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ScopeError::NotInScope(_, Some(body)) => f.write_str(body),
            ScopeError::NotInScope(q, None) => write!(f, "Not in scope: {q}"),
            // # Bodies that are not upstream's are not printed
            //
            // An empty body makes the diagnostic tag-only (`scope_diagnostic`
            // drops the trail with it).  Each blank arm below is a message
            // measured against the `test/Fail` goldens to differ from
            // `Errors.hs`'s: a truncated sentence, a missing candidate list,
            // a hint this variant does not carry the data for, or a
            // placeholder.  A wrong body is worse than none.
            //
            // `NoSuchModule x` (`Errors.hs:918-941`):
            //
            // ```haskell
            // fsep $ pwords "No module" ++ [pretty x] ++ pwords ("in scope" ++ hint)
            // ```
            ScopeError::NoSuchModule(x, hint) => {
                use crate::common::pretty::{fsep, pwords, render_noted, Pretty};
                let mut ds = pwords("No module");
                ds.push(x.pretty());
                ds.extend(pwords(&format!("in scope{hint}")));
                f.write_str(&render_noted(&fsep(ds)))
            }
            // `Errors.hs:1014-1018`.
            ScopeError::InvalidPun(k, x) => write!(f, "A pun must not use the {k} {x}"),
            ScopeError::CopatternHeadNotProjection(_, x) => write!(
                f,
                "Head of copattern needs to be a projection, but {x} isn't one"
            ),
            // `Errors.hs:943`: the candidates `nameWithBinding` and
            // `explainWhyInScope` are not ported.
            ScopeError::AmbiguousName(..) => Ok(()),
            // `Errors.hs:950`: the candidates print relative to the current
            // module, with `(datatype module)`/`(record module)` and a hint
            // line; printed fully qualified here.
            ScopeError::AmbiguousModule(..) => Ok(()),
            // `Errors.hs:1443`: "Only record types have constructor names,
            // but x is a <kind>."
            ScopeError::ConstructorNameOfNonRecord(..) => Ok(()),
            // `Errors.hs:968`:
            //
            // ```haskell
            // ClashingDefinition x y suggestion -> vcat
            //   [ fsep $ pwords "Multiple definitions of" ++ [ pretty x <> "." ] ++ clashingWith y
            //   , fromMaybe empty $ fmap hint suggestion
            //   ]
            // ```
            //
            // The `suggestion` (#4435) is not carried: an error that would
            // have one ([`ClashingWith::Suggested`]) prints its header only.
            ScopeError::ClashingDefinition(_, x, w) => match clashing_with_doc(x, w) {
                Some(d) => {
                    use crate::common::pretty::{fsep, pwords, text};
                    let mut ds = pwords("Multiple definitions of");
                    ds.push(text(format!("{x}.")));
                    ds.extend(d);
                    write!(f, "{}", crate::common::pretty::render_noted(&fsep(ds)))
                }
                None => Ok(()),
            },
            ScopeError::ClashingModule(..) => Ok(()),
            // `fsep $ pwords "Duplicate definition of module" ++ [prettyTCM x
            // <> "."] ++ pwords "Previous definition of" ++ [help m] ++
            // pwords "module" ++ [prettyTCM x] ++ pwords "at" ++ [prettyTCM r]`
            // (`Errors.hs:1842`).
            ScopeError::ShadowedModule(x, p) => {
                use crate::scope::base::DataOrRecordModule as D;
                let help = match p.data_or_record {
                    None => "",
                    Some(D::IsDataModule) => "(datatype) ",
                    Some(D::IsRecordModule) => "(record) ",
                };
                use crate::common::pretty::{fsep, pwords, text};
                let mut ds = pwords("Duplicate definition of module");
                ds.push(text(format!("{x}.")));
                ds.extend(pwords("Previous definition of"));
                ds.extend(pwords(help));
                ds.extend(pwords("module"));
                ds.push(text(x.to_string()));
                ds.extend(pwords("at"));
                // `prettyTCM r`.
                ds.push(if p.range.to_string().is_empty() {
                    text("")
                } else {
                    crate::common::pretty::Pretty::pretty(&p.range)
                });
                f.write_str(&crate::common::pretty::render_noted(&fsep(ds)))
            }
            // `Errors.hs:1335`.
            ScopeError::NeedOptionCopatterns(_) => {
                f.write_str("Option --copatterns needed to enable destructor patterns")
            }
            ScopeError::QualifiedLocalModule(_) => {
                f.write_str("Local modules cannot have qualified names")
            }
            // `fwords "Missing type signature for" <+> prettyTCM info`: the
            // left-hand side itself follows, which this variant does not carry.
            ScopeError::MissingTypeSignature(_) => Ok(()),
            // `MissingTypeSignature what -> fsep $ pwords "Missing type
            // signature for" ++ [what]`, `what` = "data definition x" or
            // "record definition x".
            ScopeError::MissingDataOrRecSignature(_, is_record, x) => write!(
                f,
                "Missing type signature for {} definition {x}",
                if *is_record { "record" } else { "data" }
            ),
            // `Errors.hs:1031`.
            ScopeError::DeclarationsAfterTopLevelModule(_) => {
                f.write_str("No declarations allowed after top-level module.")
            }
            ScopeError::IllegalDeclarationBeforeTopLevelModule(_) => {
                f.write_str("Illegal declaration(s) before top-level module")
            }
            // Upstream (`Errors.hs:723`/`:728`) prints the offending binding
            // itself -- "(let open Star) is not allowed in a telescope here."
            // -- but neither variant carries it, only its `Range`, so the
            // subject is left out.  Splitting the *name* is what this is for;
            // the body stays as unspecific as it already was.
            // These four are placeholders: the subject of the sentence is not
            // carried, or the variant is a `Debug` dump.
            ScopeError::IllegalLetInTelescope(_) | ScopeError::IllegalPatternInTelescope(_) => Ok(()),
            ScopeError::FixityError(_) => Ok(()),
            // `NicifierError e -> pretty e` (`Errors.hs`), the nicifier's
            // `Pretty DeclarationException'` (`Concrete/Definitions/Errors.hs:425`).
            ScopeError::NicifierError(e) => {
                f.write_str(&crate::common::pretty::render_noted(&e.exception.pretty()))
            }
            ScopeError::OperatorError(_, _, Some(body)) => f.write_str(body),
            // `Errors.hs`' `NoParseForApplication`/`AmbiguousParseForApplication`
            // and the left-hand-side variants print the expression and the
            // operators of the grammar; not rendered here.
            ScopeError::OperatorError(..) => Ok(()),
            ScopeError::BadImportDirective(..) => Ok(()),
            ScopeError::RepeatedVariablesInPattern(_, xs) => {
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
            // Upstream prints the argument with its hiding (`⦃ .x ⦄`); the
            // expression carried here is the bare projection.
            ScopeError::IllegalHidingInPostfixProjection(..) => Ok(()),
            // `Errors.hs`: "Syntax error: " and the message.
            ScopeError::SyntaxError(_, s) => write!(f, "Syntax error: {s}"),
            // "<e> is not a valid expression." needs the concrete printer.
            ScopeError::NotAnExpression(_) => Ok(()),
            ScopeError::IllformedProjectionPatternConcrete(_) => Ok(()),
            // `Errors.hs:900`.
            ScopeError::BothWithAndRHS(_) => f.write_str("Unexpected right hand side"),
            ScopeError::NotAValidLetExpression(_, w) => f.write_str(w.verbalize()),
            ScopeError::NotAValidLetBinding(_, w) => f.write_str(match w {
                Some(w) => w.verbalize(),
                None => "Not a valid let binding",
            }),
            ScopeError::AsPatternInPatternSynonym(_) => {
                f.write_str("@-patterns are not allowed in pattern synonyms")
            }
            // `Errors.hs:1089`: `fsep $ pwords "…"`.
            ScopeError::DotPatternInPatternSynonym(_) => f.write_str(&crate::common::pretty::render_noted(
                &crate::common::pretty::fwords(
                    "Dot or equality patterns are not allowed in pattern synonyms. \
                     Maybe use '_' instead.",
                ),
            )),
            // `Errors.hs:1126`: `fsep $ pwords "Unused variable in pattern
            // synonym: " ++ [pretty x]`.
            ScopeError::UnusedVariableInPatternSynonym(x) => {
                use crate::common::pretty::{fsep, pwords, render_noted, text};
                let mut ds = pwords("Unused variable in pattern synonym: ");
                ds.push(text(x.to_string()));
                f.write_str(&render_noted(&fsep(ds)))
            }
            // `Errors.hs:1109-1113`.
            ScopeError::IllegalInstanceVariableInPatternSynonym(x) => {
                use crate::common::pretty::{fsep, pwords, render_noted, text};
                let mut ds = pwords("Variable is bound as instance in pattern synonym,");
                ds.extend(pwords("but does not resolve as instance in pattern: "));
                ds.push(text(x.to_string()));
                f.write_str(&render_noted(&fsep(ds)))
            }
            // `Errors.hs:1115-1124`: the sentence, and the binding site on a
            // line of its own (`vcat`).
            ScopeError::PatternSynonymArgumentShadows(k, x, ys) => {
                use crate::common::pretty::{fsep, pwords, render_noted, text, vcat};
                let mut ds = pwords("Pattern synonym variable");
                ds.push(text(x.to_string()));
                ds.push(text("shadows"));
                ds.push(text(k.to_string()));
                ds.extend(pwords("defined at:"));
                let site = text(ys.head().name.name.binding_site.to_string());
                f.write_str(&render_noted(&vcat([fsep(ds), site])))
            }
            ScopeError::UnboundVariablesInPatternSynonym(_, xs) => {
                write!(f, "Unbound variables in pattern synonym: {}", Spaced(xs))
            }
            ScopeError::PatternSynonymExpansion(_, e) => write!(f, "{e}"),
            ScopeError::DuplicateConstructors(_, xs) => {
                let s = if xs.len() == 1 { "constructor" } else { "constructors" };
                write!(f, "Duplicate {s} in datatype: {}", Spaced(xs))
            }
            ScopeError::DuplicateFields(_, xs) => {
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
            // `Errors.hs:1591-1593`: `fsep $ pwords "…" ++ [ parens $ "see"
            // <+> githubIssue 8698 ]`.  The quotes are the `test/Fail`
            // goldens' (`'where'`), which postdate the backquoted source.
            ScopeError::NamedWhereModuleUnderWith(_) => {
                use crate::common::pretty::{fsep, github_issue, parens, pwords, render_noted, text};
                let mut ds = pwords(
                    "Named 'where' modules are disallowed under 'with' or 'rewrite' since Agda 2.9.0",
                );
                ds.push(parens(text("see").beside_sp(github_issue(8698))));
                f.write_str(&render_noted(&fsep(ds)))
            }
            ScopeError::GeneralizeNotSupportedHere(_, x) => {
                write!(f, "Generalizable variable {x} is not supported here")
            }
            ScopeError::GeneralizedVarInLetOpenedModule(_, x) => write!(
                f,
                "Cannot use generalized variable from let-opened module: {}",
                x.name
            ),
            // `Errors.hs:271-273`: `fwords err`, reflowed.
            ScopeError::DoNotationError(_, msg) | ScopeError::IdiomBracketError(_, msg) => {
                f.write_str(&crate::common::pretty::render_noted(&crate::common::pretty::fwords(msg)))
            }
            ScopeError::FileNotFound(_, msg) => f.write_str(msg),
            // `Errors.hs:1392-1432`:
            //
            // ```haskell
            // CannotQuote what -> do
            //   fwords "`quote' expects an unambiguous defined name," $$ do
            //   fsep $ pwords "but here the argument is" ++ case what of …
            // ```
            //
            // `CannotQuoteAmbiguous xs` prints the alternatives, which this
            // variant does not carry: tag-only.
            ScopeError::CannotQuote(_, w, what) => {
                use crate::abstract_syntax::CannotQuote as Q;
                use crate::common::pretty::{fsep, fwords, pwords, render_noted};
                let what: &str = match (w, what) {
                    (Q::Nothing, _) => "missing",
                    (Q::Hidden, _) => "implicit",
                    (Q::Expression | Q::Pattern, Some(s)) => s,
                    _ => return Ok(()),
                };
                let mut ds = pwords("but here the argument is");
                ds.extend(pwords(what));
                let d = fwords("`quote' expects an unambiguous defined name,").above(fsep(ds));
                f.write_str(&render_noted(&d))
            }
            // `Errors.hs:677-688`: `NoBindingForBuiltin x`, whose wording
            // depends on the builtin.
            ScopeError::NoBindingForBuiltin(_, b) => {
                use crate::common::pretty::{fsep, pwords, render_noted, text};
                let b = b.to_string();
                let mut ds = pwords(if matches!(b.as_str(), "ZERO" | "SUC" | "REFL") {
                    "No binding for builtin"
                } else {
                    "No binding for builtin thing"
                });
                ds.push(text(format!("{b},")));
                ds.extend(pwords(&match b.as_str() {
                    "ZERO" | "SUC" => "use {-# BUILTIN NATURAL name #-} to bind builtin natural \
                                       numbers to the type 'name'"
                        .to_string(),
                    "REFL" => "use {-# BUILTIN EQUALITY name #-} to bind the builtin equality \
                               type to 'name'"
                        .to_string(),
                    _ => format!("use {{-# BUILTIN {b} name #-}} to bind it to 'name'"),
                }));
                f.write_str(&render_noted(&fsep(ds)))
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
    /// A warning whose `prettyWarning` depends on its payload, rendered at the
    /// raise site: the range, upstream's `warningName` spelling, and the body
    /// document exactly as `Agda/TypeChecking/Pretty/Warning.hs` prints it.
    ///
    /// The payload upstream (a name, a qualifier string) is only ever read by
    /// that printer and by `warningName`, so carrying the rendered text loses
    /// nothing a reader here needs.  Every constructor site cites the
    /// `Pretty/Warning.hs` line it transcribes.
    Rendered(Range, &'static str, Box<str>),
    /// A [`ScopeWarning::Rendered`] import-directive warning whose
    /// `warningHighlighting` is `foldMap deadcodeHighlighting xs`
    /// (`Interaction/Highlighting/Generate.hs:450-481`): the ranges of the
    /// `xs` its payload names, in order.
    RenderedDeadcode(Range, &'static str, Box<str>, Vec<Range>),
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
    /// `translation::concrete_to_abstract::import_primitives`.  The scope
    /// checker reads only the second half; the first is the driver's
    /// (`agda-cli`'s `FileImports::import_primitive_modules`, which takes the
    /// main file's flag directly).
    pub load_primitives: bool,
    /// `optProp`: `Prop` is a sort, so `importPrimitives` brings it in too.
    pub prop: bool,
    /// `optTwoLevel`: likewise for `SSet`.
    pub two_level: bool,
    /// `UnusedImports` warnings are on: `registerModuleOpening` records.
    pub warn_unused_imports: bool,
    /// Scope annotations (`ScopedDecl`, `ScopedExpr`, a meta's `metaScope`)
    /// keep only what the type checker reads of them: the current module and
    /// the in-scope set.  See [`ScopeM::snapshot`].  The driver sets it for
    /// every module it checks; nothing past the scope checker reads more.
    pub slim_snapshots: bool,
    /// `rewritingOption` (`optRewriting`): read by the `REWRITE` pragma
    /// (`ConcreteToAbstract.hs:3092`), which is dropped with a `UselessPragma`
    /// warning when it is off.
    pub rewriting: bool,
    /// `optHiddenArgumentPuns`: read by `expandPunsOpt`
    /// (`ConcreteToAbstract.hs:3685-3690`) at every pattern the scope checker
    /// parses.
    pub hidden_argument_puns: bool,
    /// `optCopatterns`: read by `toAbstract LeftHandSide`
    /// (`ConcreteToAbstract.hs:3667`), which rejects a copattern left-hand
    /// side with `NeedOptionCopatterns` when it is off.
    pub copatterns: bool,
    /// The type checker checks this module's declarations knowing the
    /// current module (the checked file, as opposed to an import, whose
    /// top-level declarations the driver hands it flattened): a pragma's
    /// "same module as the definition" test (`Rules/Decl.hs:853`) is then
    /// left to it, and so is the warning.
    pub checker_tests_pragma_modules: bool,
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
            slim_snapshots: false,
            rewriting: false,
            hidden_argument_puns: false,
            copatterns: true,
            checker_tests_pragma_modules: false,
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
    /// `envCurrentOpaqueId`: the innermost enclosing `opaque` block.
    ///
    /// Read by `concrete_to_abstract`'s `unfold_function` (which records a
    /// definition as belonging to the block), `context_is_opaque` (which
    /// stamps `defOpaque` on its `DefInfo`), `not_affected_by_opaque`, and
    /// the `NiceOpaque` arm itself (`opaqueParent`).
    pub current_opaque: Option<crate::common::OpaqueId>,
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

    /// The `ScopeCheckDeclaration` frame (`eCall`) the next `resolve_import`
    /// is asked under, rendered: `createInterface` of a module that import
    /// triggers runs inside it, so the warnings that module raises outside
    /// any frame of its own carry it (`Imports.hs:1374`).  A resolver that
    /// loads nothing ignores it.
    fn note_import_call(&mut self, _call: Option<String>) {}

    /// `envRange` the next `resolve_import` is asked under:
    /// `scopeCheckImport r`'s `setCurrentRange r`.  An error the import
    /// raises at the importer (`CyclicModuleDependency`, `InfectiveImport`,
    /// `SolvedButOpenHoles`) is reported there.  A resolver that loads
    /// nothing ignores it.
    fn note_import_range(&mut self, _r: Range) {}
}

/// What [`ImportResolver::resolve_import`] hands back.
#[derive(Clone, Debug)]
pub struct ImportedScope {
    /// The abstract name of the imported module.
    pub name: ModuleName,
    /// Its scope and those of its submodules, to be merged into
    /// [`ScopeInfo::modules`].
    pub modules: Vec<(ModuleName, Scope)>,
    /// `iUserWarnings`, unioned over the module's own imports: every
    /// `WARNING_ON_USAGE` in its cone (see [`ScopeM::user_warnings`]).
    pub user_warnings: Vec<(QName, Box<str>)>,
    /// `iImportWarning`: the module's `WARNING_ON_IMPORT` text.
    pub import_warning: Option<Box<str>>,
    /// `iPatternSyns` of the module and, transitively, of everything it
    /// imported: what `mergeInterface` unions into `stPatternSynImports`.
    pub pattern_syns: crate::abstract_syntax::PatternSynDefns,
    /// Every `FROMNAT`/`FROMNEG`/`FROMSTRING` binding the module and its
    /// transitive imports made; see [`ScopeM::untyped_builtins`].
    pub untyped_builtins: Vec<(BuiltinId, QName)>,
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
    /// For each of [`ScopeM::warnings`], `envRange` where it was raised
    /// ([`ScopeM::warning_env_range`]): the range of the `NonFatalErrors`
    /// that `warnings'` throws for it under `-Werror`
    /// (`TypeChecking/Warnings.hs:159`, `typeError'`'s closure).  `None`
    /// where this port does not know it.  Pushed beside the warnings, so
    /// aligned with them as the scope check leaves them.
    pub warning_ranges: Vec<Option<Range>>,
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
    /// The abstract directive (`adir`) the last [`ScopeM::apply_import_directive_m`]
    /// built, for the caller that puts it into the abstract syntax
    /// (`take_abstract_directive`).
    pub last_abstract_directive: Option<crate::abstract_syntax::ImportDirective>,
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
    pub unresolved_imports: Vec<UnresolvedImport>,
    /// What each import's `Map.unionWith mergeScope` left in `scope.modules`
    /// for a module, and every imported scope merged into that entry since:
    /// `(result, inputs)`.  An import's map carries every module its own
    /// scope check saw, so the same scope of a module arrives once per
    /// importer of it; once an entry has been merged it is no longer the
    /// arriving scope by sharing, and each later arrival rebuilt the merge
    /// (a file importing all 1004 modules of TypeTopology spent most of its
    /// 43 seconds there).  `mergeScope` is idempotent in its second argument
    /// (left-biased unions, keys included, and `List1.union`), so merging an
    /// input again into a result it already went into changes nothing, and
    /// is skipped -- only while the entry is still that result *by sharing*:
    /// anything else that rewrites the entry starts the record afresh.  Not
    /// upstream state.
    pub merged_imports: BTreeMap<ModuleName, (crate::scope::base::Scope, Vec<crate::scope::base::Scope>)>,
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
    /// The counter `fresh :: ScopeM OpaqueId` draws from; paired with the
    /// supply's module hash.
    pub opaque_next: u64,
    /// `opaqueDecls` of each `opaque` block being scope-checked: the names
    /// `unfoldFunction` recorded as defined *directly* in it.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream keeps the whole `OpaqueBlock` in `stOpaqueBlocks`, a field of
    /// the type checker's state, because `ConcreteToAbstract` runs in `TCM`.
    /// Here the scope checker has no `TCState`, so the block is handed over
    /// in the abstract syntax instead: `NiceOpaque`'s `A.UnfoldingDecl`
    /// carries the block's id, parent, unfolding clause and these
    /// declarations, and `agda_tc::opacity::register_opaque_blocks` builds
    /// (and saturates) `stOpaqueBlocks` from it before the type checker runs.
    pub opaque_decls: BTreeMap<crate::common::OpaqueId, Vec<QName>>,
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
    /// [`ScopeM::unrecorded_frames`] when `env.range` was last set (by a
    /// declaration's bracket or a [`ScopeM::with_range`]).  While no
    /// expression frame has been entered since, `env.range` is upstream's
    /// `envRange` exactly; see [`ScopeM::error_range`].
    pub range_set_at: u32,
    /// The innermost `ScopeCheckExpr` frame an error came up through, when
    /// it was an identifier (`toAbstractIdent`, `ConcreteToAbstract.hs:771`):
    /// the error, the identifier, and the identifier's range (upstream's
    /// `envRange` at the throw).  Written only on the error path, and read by
    /// `to_abstract_decl` only for the very error it was written for.
    pub expr_error_frame: Option<(ScopeError, Box<crate::concrete::Expr>, Range)>,
    /// Record *every* `ScopeCheckExpr e` frame an error comes up through, not
    /// only an identifier's: `to_abstract_expr` keeps a copy of each
    /// expression it enters and, when the expression fails with an error no
    /// inner frame has claimed, writes it to [`ScopeM::expr_error_frame`].
    /// Quadratic in the expression's depth, so off for a load; an
    /// interaction command checking one typed expression turns it on, to
    /// print upstream's `when scope checking e` for the innermost `e`.
    pub record_expr_frames: bool,
    /// With [`ScopeM::record_expr_frames`]: an error that came up through a
    /// bracket upstream pushes a frame of another kind for
    /// (`ScopeCheckDeclaration`, `ScopeCheckLHS`) before reaching any
    /// expression.  Its innermost frame is not an expression, so no
    /// enclosing expression may claim it.
    pub expr_frame_poison: Option<ScopeError>,
    /// A `let` binding's left-hand side that does not parse
    /// (`letToAbstract`'s `parseLHS`, `ConcreteToAbstract.hs:1828`): the
    /// error as raised (with no body), its rendered body, and
    /// [`ScopeM::unrecorded_frames`] at the raise.  The `let` expression's
    /// arm claims it, as the innermost `ScopeCheckExpr` frame, when no
    /// expression frame was entered in between.  Written on the error path
    /// only.
    pub let_lhs_error: Option<(ScopeError, Box<str>, u32)>,
    /// `expectedMName` of `toAbstract (TopLevel src expectedMName ds)`, as
    /// the one thing the top-level check reads from it: its name parts, when
    /// the caller knows them.
    ///
    /// Upstream it is always known.  For the file on the command line it is
    /// `Agda.Interaction.Imports.moduleName` (`Imports.hs:233`), which for a
    /// headerless file is `rootNameModule file`; for an import it is the name
    /// the import spelled.  `None` here means "the caller did not say", and
    /// the issue-#1077 check in
    /// `translation::concrete_to_abstract::scope_check_module` then does not
    /// run, so a caller that leaves it `None` must refuse that shape some
    /// other way (`agda-cli`'s `front_end_certifiable` does, for every
    /// caller).
    pub expected_module_name: Option<Vec<String>>,
    /// `getUserWarnings`: `stImportedUserWarnings` ∪ `stLocalUserWarnings`,
    /// the `WARNING_ON_USAGE` texts by name.  Written by the pragma
    /// (`ConcreteToAbstract.hs:3263`) and by every import, which brings the
    /// imported module's own map — itself already the union over *its*
    /// imports, so the whole cone is here, as `mergeInterface` makes it.
    pub user_warnings: BTreeMap<QName, Box<str>>,
    /// `stWarningOnImport`: this module's `WARNING_ON_IMPORT` text, raised
    /// by every module that imports it (`Imports.hs:466`).
    pub warning_on_import: Option<Box<str>>,
    /// `stPatternSyns`: the pattern synonyms this module defines, *expanded*
    /// (`ConcreteToAbstract.hs:2239-2240`: "Expanding pattern synonyms already
    /// at definition makes it easier to fold them back when printing").
    ///
    /// Upstream keeps it in `TCState`'s `PreScopeState`, which the type
    /// checker reads through `lookupPatternSyn`.  Here the scope checker owns
    /// it, hands it out in [`crate::translation::concrete_to_abstract::TopLevelInfo`]
    /// and [`ImportedScope`], and the driver gives the type checker the union.
    pub pattern_syns: crate::abstract_syntax::PatternSynDefns,
    /// `stPatternSynImports`: those of every module imported so far,
    /// transitively (`Imports.hs:402`, `Map.union imp patsyns`).
    pub pattern_syn_imports: crate::abstract_syntax::PatternSynDefns,
    /// The `FROMNAT`, `FROMNEG` and `FROMSTRING` entries of the builtin table
    /// (`stLocalBuiltins` ∪ `stImportedBuiltins`), as far as the scope check
    /// has got.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream `ConcreteToAbstract` runs in `TCM` and reads the builtin
    /// table with `getBuiltin'` when it meets a literal
    /// (`ConcreteToAbstract.hs:881`), and it is the scope checker itself that
    /// writes these three entries, through `bindUntypedBuiltin`
    /// (`ConcreteToAbstract.hs:3154`, `Rules/Builtin.hs:922`).  The table
    /// belongs to `agda-tc` here, so the scope checker keeps its own copy of
    /// exactly the three untyped builtins: written by the `BUILTIN` pragma
    /// arm, and merged in from every import through
    /// [`ImportedScope::untyped_builtins`], which is how `mergeInterface`
    /// makes an imported module's (and, transitively, its imports') builtins
    /// visible.  `agda-tc` still binds its own table from the surviving
    /// `A.BuiltinPragma`, and that is where a bad or duplicate binding is
    /// rejected.
    pub untyped_builtins: BTreeMap<BuiltinId, QName>,
    /// While non-zero, [`ScopeM::snapshot`] keeps whole scopes even under
    /// [`ScopeOptions::slim_snapshots`]: inside an `unquoteDecl`/`unquoteDef`'s
    /// expression, whose metaprogram may print names (`formatErrorParts`,
    /// whose `prettyTCM` reads the inverse maps and the locals of `getScope`).
    pub full_snapshots: u32,
    /// How many [`ScopeM::snapshot`]s have been taken: the last one's
    /// [`ScopeInfo::serial`].
    snapshots: std::cell::Cell<u32>,
    /// See [`ScopeM::collect_snapshots`].
    collected: std::cell::RefCell<Option<Vec<std::rc::Rc<ScopeInfo>>>>,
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
    /// `ScopeCheckExpr e`.  Pushed only where a warning needs it and the cost
    /// of owning `e` is paid at most once per raise: see
    /// `translation::concrete_to_abstract::to_abstract_expr` for why it is
    /// not pushed at every node.
    Expr(Box<crate::concrete::Expr>),
    /// `ScopeCheckLHS x p`: the definition's name and the left-hand side as
    /// written.  Pushed only for a left-hand side with a face constraint
    /// (`mergeEqualPs`'s warnings).
    LHS(crate::concrete::QName, Box<crate::concrete::Pattern>),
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
                let mut out = format!("when scope checking the {plural}");
                for d in ds.iter() {
                    // `nest 2` applied to a `vcat`: every line of every
                    // declaration is indented, not only the first.
                    for line in crate::common::pretty::pretty_show(d).lines() {
                        out.push_str(&format!("\n  {line}"));
                    }
                }
                // The same text as a document, for its regions.
                {
                    use crate::common::pretty::{fsep, nest, pwords, text, vcat, Pretty};
                    let mut head = pwords("when scope checking the");
                    head.push(text(plural));
                    let doc = fsep(head).above(nest(2, vcat(ds.iter().map(|d| d.pretty()).collect::<Vec<_>>())));
                    let t = crate::common::pretty::AnnText::of_doc(&doc);
                    if t.text == out {
                        crate::common::pretty::note_annotations(&t);
                    }
                }
                f.write_str(&out)
            }
            // `ScopeCheckExpr e -> fsep $ pwords "when scope checking" ++ [pretty e]`
            // (`Pretty/Call.hs:193`).
            ScopeCall::Expr(e) => {
                use crate::common::pretty::{fsep, pwords, Pretty};
                let mut ds = pwords("when scope checking");
                ds.push(e.as_ref().pretty());
                write!(f, "{}", crate::common::pretty::render_noted(&fsep(ds)))
            }
            // `ScopeCheckLHS x p ->
            //    fsep $ pwords "when scope checking the left-hand side" ++ [pretty p] ++
            //           pwords "in the definition of" ++ [pretty x]`
            // (`Pretty/Call.hs:201`).
            ScopeCall::LHS(x, p) => {
                use crate::common::pretty::{fsep, pwords, Pretty};
                let mut ds = pwords("when scope checking the left-hand side");
                ds.push(p.as_ref().pretty());
                ds.extend(pwords("in the definition of"));
                ds.push(x.pretty());
                write!(f, "{}", crate::common::pretty::render_noted(&fsep(ds)))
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

/// The part of a [`ScopeM`] that outlives one scope check: what an
/// interaction command needs to scope-check an expression *later*, in the
/// scope of an interaction point (`Agda.Interaction.BasicOps.parseExprIn`'s
/// `concreteToAbstract (clScope mi) e`).
///
/// # Deviation from the Haskell original
///
/// Upstream's scope checker runs in `TCM`, so the state an interaction
/// command scope-checks in is simply the `TCState` the load left behind.
/// Here the scope checker's state is a struct that is dropped at the end of
/// the load, so the pieces a later expression can touch are kept: the name
/// supply (a name minted later must not collide with one minted during the
/// load), the interaction points (a `?` in a given expression is a *new*
/// point), the options, the sort names and the pattern synonyms.
#[derive(Clone, Debug)]
pub struct ScopeResume {
    pub supply: NameIdSupply,
    pub options: ScopeOptions,
    pub sort_names: BTreeSet<QName>,
    pub interaction_points: Vec<ScopeInteractionPoint>,
    pub pattern_syns: crate::abstract_syntax::PatternSynDefns,
    pub pattern_syn_imports: crate::abstract_syntax::PatternSynDefns,
    pub untyped_builtins: BTreeMap<BuiltinId, QName>,
    pub user_warnings: BTreeMap<QName, Box<str>>,
}

impl<'a> ScopeM<'a> {
    /// [`ScopeResume`], taken from a finished scope check.
    #[must_use]
    pub fn suspend(&self) -> ScopeResume {
        ScopeResume {
            supply: self.supply.clone(),
            options: self.options.clone(),
            sort_names: self.sort_names.clone(),
            interaction_points: self.interaction_points.clone(),
            pattern_syns: self.pattern_syns.clone(),
            pattern_syn_imports: self.pattern_syn_imports.clone(),
            untyped_builtins: self.untyped_builtins.clone(),
            user_warnings: self.user_warnings.clone(),
        }
    }

    /// A scope state that continues a [`ScopeResume`] in `scope`, the scope of
    /// the place an expression is to be checked in.
    pub fn resume(
        imports: &'a mut dyn ImportResolver,
        r: &ScopeResume,
        scope: ScopeInfo,
    ) -> ScopeM<'a> {
        let mut sm = ScopeM::new(imports);
        sm.scope = scope;
        sm.supply = r.supply.clone();
        sm.options = r.options.clone();
        sm.sort_names = r.sort_names.clone();
        sm.interaction_points = r.interaction_points.clone();
        sm.pattern_syns = r.pattern_syns.clone();
        sm.pattern_syn_imports = r.pattern_syn_imports.clone();
        sm.untyped_builtins = r.untyped_builtins.clone();
        sm.user_warnings = r.user_warnings.clone();
        sm
    }

    /// Write back what a resumed check changed (`ScopeM::resume`).
    pub fn save_into(&self, r: &mut ScopeResume) {
        r.supply = self.supply.clone();
        r.interaction_points = self.interaction_points.clone();
    }

    /// A fresh scope state whose current module is the anonymous root one,
    /// exactly as `initScopeState` leaves it.
    pub fn new(imports: &'a mut dyn ImportResolver) -> ScopeM<'a> {
        ScopeM {
            scope: ScopeInfo::empty(),
            supply: NameIdSupply::new(ModuleNameHash::NONE),
            polarities: BTreeMap::new(),
            warnings: Vec::new(),
            warning_ranges: Vec::new(),
            env: ScopeEnv::default(),
            options: ScopeOptions::default(),
            unused_imports: UnusedImportsState::default(),
            sort_names: BTreeSet::new(),
            last_abstract_directive: None,
            generalized_vars: None,
            imports,
            unresolved_imports: Vec::new(),
            merged_imports: BTreeMap::new(),
            interaction_points: Vec::new(),
            opaque_next: 0,
            opaque_decls: BTreeMap::new(),
            error_call: None,
            current_call: None,
            unrecorded_frames: 0,
            range_set_at: 0,
            expr_error_frame: None,
            record_expr_frames: false,
            expr_frame_poison: None,
            let_lhs_error: None,
            expected_module_name: None,
            user_warnings: BTreeMap::new(),
            warning_on_import: None,
            pattern_syns: BTreeMap::new(),
            pattern_syn_imports: BTreeMap::new(),
            untyped_builtins: BTreeMap::new(),
            full_snapshots: 0,
            snapshots: std::cell::Cell::new(0),
            collected: std::cell::RefCell::new(None),
        }
    }

    /// `raiseWarningsOnUsage d` (`TypeChecking/Warnings.hs:174-178`):
    ///
    /// ```haskell
    /// mapM_ (warning . UserWarning) =<< Map.lookup d <$> getUserWarnings
    /// ```
    ///
    /// at `envRange` and under the live frame; `UserWarning str` prints as
    /// `text str` (`Pretty/Warning.hs:297`).
    pub fn raise_warnings_on_usage(&mut self, d: &QName) {
        if let Some(s) = self.user_warnings.get(d).cloned() {
            let r = self.call_range();
            self.warn(ScopeWarning::Rendered(r, "UserWarning", s));
        }
    }

    /// `lookupSinglePatternSyn` (`TypeChecking/Monad/State.hs:587`): the local
    /// definitions first, then the imported ones.
    pub fn lookup_single_pattern_syn(&self, x: &QName) -> Option<crate::abstract_syntax::PatternSynDefn> {
        self.pattern_syns
            .get(x)
            .or_else(|| self.pattern_syn_imports.get(x))
            .cloned()
    }

    /// `getAllPatternSyns`: `Map.union <$> getPatternSyns <*> getPatternSynImports`.
    pub fn all_pattern_syns(&self) -> crate::abstract_syntax::PatternSynDefns {
        let mut m = self.pattern_syn_imports.clone();
        for (k, v) in &self.pattern_syns {
            m.insert(k.clone(), v.clone());
        }
        m
    }

    /// Merge an import's untyped builtins (see [`ScopeM::untyped_builtins`]).
    ///
    /// Upstream a second, *different* binding of one builtin arriving by
    /// import is `DuplicateBuiltinBinding` from `mergeInterface`.  That error
    /// is not raised from here, so this refuses rather than pick a winner a
    /// literal would then elaborate to.
    pub fn merge_untyped_builtins(
        &mut self,
        r: &Range,
        bs: &[(BuiltinId, QName)],
    ) -> ScopeResult<()> {
        for (b, q) in bs {
            match self.untyped_builtins.get(b) {
                Some(q0) if q0 != q => {
                    return Err(ScopeError::Unsupported(
                        r.clone(),
                        "two imports bind one builtin (FROMNAT/FROMNEG/FROMSTRING or a sort) to different \
                         names (mergeInterface's DuplicateBuiltinBinding)",
                    ));
                }
                Some(_) => {}
                None => {
                    self.untyped_builtins.insert(*b, q.clone());
                }
            }
            // `canHaveSuffixTest` (`Scope/Monad.hs:408-416`) reads the six
            // sort builtins out of the merged builtin table, so an imported
            // sort binding licenses the suffixed reading (`Type₁` for a
            // renamed `Set`) in the importer exactly as a local one does.
            if matches!(
                b,
                BuiltinId::BuiltinProp
                    | BuiltinId::BuiltinSet
                    | BuiltinId::BuiltinStrictSet
                    | BuiltinId::BuiltinPropOmega
                    | BuiltinId::BuiltinSetOmega
                    | BuiltinId::BuiltinSSetOmega
            ) {
                self.sort_names.insert(q.clone());
            }
        }
        Ok(())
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

    /// `createBoundNamesForGeneralizables` (`ConcreteToAbstract.hs:2832`): a
    /// fresh local `Name` for each generalisable `variable`, with the
    /// variable's own concrete name and fixity.
    pub fn create_bound_names_for_generalizables(
        &mut self,
        vs: &BTreeSet<QName>,
    ) -> BTreeMap<QName, crate::abstract_syntax::name::Name> {
        vs.iter()
            .map(|q| {
                let x = q.name.concrete.clone();
                let fx = q.name.fixity.clone();
                (q.clone(), self.fresh_abstract_name(fx, x))
            })
            .collect()
    }

    /// `bindGeneralizables` (`ConcreteToAbstract.hs:2850`): bind each
    /// generalised `variable`'s concrete name as a lambda-bound local standing
    /// for the parameter generalisation will introduce.
    pub fn bind_generalizables(
        &mut self,
        vars: &BTreeMap<QName, crate::abstract_syntax::name::Name>,
    ) {
        for (q, y) in vars {
            self.bind_variable(
                crate::scope::base::BindingSource::LambdaBound,
                q.name.concrete.clone(),
                y.clone(),
            );
        }
    }

    /// `collectAndBindGeneralizables` (`ConcreteToAbstract.hs:2839`).
    ///
    /// ```haskell
    /// collectAndBindGeneralizables m = do
    ///   fvBefore <- length <$> getLocalVars
    ///   (s, res) <- collectGeneralizables m
    ///   fvAfter  <- length <$> getLocalVars
    ///   binds <- createBoundNamesForGeneralizables s
    ///   outsideLocalVars (fvAfter - fvBefore) $ bindGeneralizables binds
    ///   return (binds, res)
    /// ```
    ///
    /// Issue #3735: the generalised variables are bound *outside* the
    /// variables `m` itself bound, so a telescope binder of the same name
    /// still shadows them.
    pub fn collect_and_bind_generalizables<A>(
        &mut self,
        k: impl FnOnce(&mut Self) -> A,
    ) -> (BTreeMap<QName, crate::abstract_syntax::name::Name>, A) {
        let before = self.local_vars().len();
        let (s, a) = self.collect_generalizables(k);
        let after = self.local_vars().len();
        let binds = self.create_bound_names_for_generalizables(&s);
        self.outside_local_vars(after.saturating_sub(before), |sm| sm.bind_generalizables(&binds));
        (binds, a)
    }

    /// `addGeneralizable`: note a `variable` used here, or say why it cannot
    /// be generalised.
    ///
    /// `at` is upstream's `envRange` at the call, which the errors are
    /// reported at: for an identifier in an expression that is the
    /// identifier itself (its `ScopeCheckExpr` frame).
    pub fn add_generalizable(&mut self, d: &AbstractName, at: Range) -> ScopeResult<()> {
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
                    at,
                    Box::new(d.name.clone()),
                )),
            },
            KindOfName::DisallowedGeneralizeName => {
                Err(ScopeError::GeneralizedVarInLetOpenedModule(
                    at,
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
        self.warning_ranges.push(self.warning_env_range());
    }

    /// `envRange` as a warning raised now would see it, when this port
    /// knows it: the innermost `setCurrentRange` (or declaration frame),
    /// unless an expression frame upstream would have pushed has been
    /// entered since (see [`ScopeM::error_range`]).
    pub fn warning_env_range(&self) -> Option<Range> {
        (!self.env.range.is_none() && self.unrecorded_frames <= self.range_set_at)
            .then(|| self.env.range.clone())
    }

    /// `envRange`, where upstream's `typeError` reports an error that carries
    /// no range of its own: the innermost `setCurrentRange`, or the range of
    /// the innermost `traceCall (ScopeCheckDeclaration d)`.
    ///
    /// `fallback` is used outside every such bracket, and inside an
    /// expression entered since the range was set.  Upstream's `traceCall
    /// (ScopeCheckExpr e)` sets `envRange` to `e`'s range on every expression
    /// node, and this port does not keep those frames (see
    /// [`ScopeM::unrecorded_frames`]), so there the declaration's range would
    /// name an outer call; the caller's own range is the nearer
    /// approximation.  A `setCurrentRange` inside an expression
    /// ([`ScopeM::with_range`]) makes `envRange` known again.
    pub fn error_range(&self, fallback: &Range) -> Range {
        if self.env.range.is_none() || self.unrecorded_frames > self.range_set_at {
            fallback.clone()
        } else {
            self.env.range.clone()
        }
    }

    /// `setCurrentRange`.
    pub fn with_range<A>(&mut self, r: Range, k: impl FnOnce(&mut Self) -> A) -> A {
        if r.is_none() {
            return k(self);
        }
        let saved = std::mem::replace(&mut self.env.range, r);
        let saved_at = std::mem::replace(&mut self.range_set_at, self.unrecorded_frames);
        let a = k(self);
        self.env.range = saved;
        self.range_set_at = saved_at;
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

    /// [`Self::local_scope`] when `binds_scope`, else
    /// [`Self::with_local_vars`].
    ///
    /// A cost optimisation with the same result as `localScope`: a caller
    /// passes `binds_scope = false` only when its own binders can change
    /// nothing in the scope but the local variables (no `let`/`open` among
    /// them), and every construct nested under it that can restores the
    /// scope itself.  Saving the whole [`ScopeInfo`] at every Pi and lambda
    /// clones the pending inverse-scope additions, a per-binder cost that
    /// grows with the module (+4.5% instructions on the A/B sample, gate t85).
    pub fn local_scope_if<A>(&mut self, binds_scope: bool, k: impl FnOnce(&mut Self) -> A) -> A {
        if binds_scope {
            self.local_scope(k)
        } else {
            self.with_local_vars(k)
        }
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

    /// [`Self::check_no_shadowing`] under the `ScopeCheckExpr` frame `frame`,
    /// when the caller owns one: the warning's `when scope checking …`
    /// trailer is the innermost `traceCall`, which for a `Pi` or a `Lam` is
    /// the expression itself.
    pub fn check_no_shadowing_in(
        &mut self,
        old: &LocalVars,
        new: &LocalVars,
        frame: Option<crate::concrete::Expr>,
    ) {
        let saved = frame.map(|e| {
            self.current_call
                .replace(std::rc::Rc::new(ScopeCall::Expr(Box::new(e))))
        });
        self.check_no_shadowing(old, new);
        if let Some(saved) = saved {
            self.current_call = saved;
        }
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
            // `Map.fromListWith (<>)` combines `new <> old`, so a later
            // (older) occurrence goes in front: the occurrences end up oldest
            // first, which `shadowingTelHighlighting`'s `List2.init` relies on.
            occs.entry(x.clone()).or_default().insert(0, x.range());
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
        for (_, v) in vars.iter() {
            note_local_binding_site(&v.var);
        }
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
        self.compute_fixities_and_polarities_at(warn, ds, Range::None, k)
    }

    /// [`ScopeM::compute_fixities_and_polarities`] under `niceDecls`'
    /// `setCurrentRange ds` (`ConcreteToAbstract.hs:1615`), as far as the
    /// warnings it raises see it: `range` is `envRange` for them.
    pub fn compute_fixities_and_polarities_at<A>(
        &mut self,
        warn: DoWarn,
        ds: &[crate::concrete::Declaration],
        range: Range,
        k: impl FnOnce(&mut Self) -> ScopeResult<A>,
    ) -> ScopeResult<A> {
        let (fixs, pols) = self.with_range(range, |s| fixities_and_polarities(s, warn, ds))?;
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
            ResolvedName::UnknownName => return Err(self.not_in_scope(x.clone())),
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
                ResolvedName::UnknownName => Err(self.not_in_scope(q)),
                r => Err(ScopeError::ConstructorNameOfNonRecord(x.range(), Box::new(r))),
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

    /// `NoSuchModule x`'s hint (`Errors.hs:934-940`), read in the scope the
    /// error is raised in:
    ///
    /// ```haskell
    /// runExceptT (tryResolveName (someKindsOfNames [DataName, RecName]) Nothing x) >>= \case
    ///   Right (DefinedName _ (AbsName y DataName _ _) _) -> return "---but a data type …"
    ///   Right (DefinedName _ (AbsName y RecName  _ _) _) -> return "---but a record type …"
    ///   _ -> return ""
    /// ```
    pub fn no_such_module_hint(&self, x: &CQName) -> &'static str {
        use crate::abstract_syntax::name::KindOfName;
        let kinds = crate::scope::base::KindsOfNames::some([KindOfName::DataName, KindOfName::RecName]);
        match self.try_resolve_name(kinds, None, x) {
            Ok(ResolvedName::DefinedName(_, d, _)) => match d.kind {
                KindOfName::DataName => {
                    "---but a data type of that name is in scope whose data module is either not defined yet or hidden"
                }
                KindOfName::RecName => {
                    "---but a record type of that name is in scope whose record module is either not defined yet or hidden (note that records defined in a `mutual' block cannot be opened in the same block)"
                }
                _ => "",
            },
            _ => "",
        }
    }

    /// `resolveModule`.
    pub fn resolve_module(&mut self, x: &CQName) -> ScopeResult<AbstractModule> {
        let ms: Vec<AbstractModule> = self.scope.scope_lookup(x);
        match ms.split_first() {
            None => Err(ScopeError::NoSuchModule(x.clone(), self.no_such_module_hint(x))),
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
        note_local_binding_site(&y);
        self.scope
            .update_locals(|vs| assoc_insert(vs, x, LocalVar::new(y, b)));
    }

    /// `unbindVariable`: temporarily remove `x`, for non-recursive `let`.
    ///
    /// ```haskell
    /// unbindVariable x = bracket_ (getLocalVars <* modifyLocalVars (AssocList.delete x)) (modifyLocalVars . const)
    /// ```
    ///
    /// `AssocList.delete` is `List.deleteBy`: it removes the *first* (newest)
    /// binding of `x` only, so an outer local of the same name becomes
    /// visible again.  Removing every binding of `x` would let `x` resolve
    /// past the outer local to a definition of that name.
    pub fn unbind_variable<A>(&mut self, x: &CName, k: impl FnOnce(&mut Self) -> A) -> A {
        let saved = self.local_vars();
        self.scope.update_locals(|mut vs| {
            if let Some(i) = vs.iter().position(|(c, _)| c == x) {
                vs.remove(i);
            }
            vs
        });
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
        let at = self.error_range(&x.range());
        let clash = |w: ClashingWith| {
            ScopeError::ClashingDefinition(at.clone(), CQName::QName(x.clone()), Box::new(w))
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

    /// `bindUnquoteConstructorName` (`ConcreteToAbstract.hs:2990`):
    ///
    /// ```haskell
    /// bindUnquoteConstructorName m p c = do
    ///   r <- resolveName (C.QName c)
    ///   fc <- getConcreteFixity c
    ///   c' <- withCurrentModule m $ freshAbstractQName fc c
    ///   let aname qn = AbsName qn QuotableName Defined noMetadata
    ///       addName = do
    ///         modifyCurrentScope $ addNameToScope (localNameSpace p) c $ aname c'
    ///         recomputeInverseScope
    ///       success = addName >> (withCurrentModule m $ addName)
    ///       failure y = typeError $ ClashingDefinition (C.QName c) y Nothing
    ///   case r of
    ///     _ | isNoName c       -> success
    ///     UnknownName          -> success
    ///     ConstructorName i ds -> if all (isJust . isConName . anameKind) ds
    ///       then success
    ///       else failure $ ClashingAbstractName $ List1.head ds
    ///     DefinedName _ d _    -> failure $ ClashingAbstractName d
    ///     FieldName ds         -> failure $ ClashingAbstractName $ List1.head ds
    ///     PatternSynResName ds -> failure $ ClashingAbstractName $ List1.head ds
    ///     VarName y _          -> failure $ ClashingQName $ qualify_ y
    ///   return c'
    /// ```
    pub fn bind_unquote_constructor_name(
        &mut self,
        m: &ModuleName,
        acc: &Access,
        c: &CName,
    ) -> ScopeResult<QName> {
        let r = self.resolve_name(&CQName::QName(c.clone()))?;
        let fc = self.concrete_fixity(c);
        let c2 = self.with_current_module(m.clone(), |sm| sm.fresh_abstract_qname(fc, c.clone()));
        let at = self.error_range(&c.range());
        let clash = |w: ClashingWith| {
            ScopeError::ClashingDefinition(at.clone(), CQName::QName(c.clone()), Box::new(w))
        };
        if !c.is_no_name() {
            match &r {
                ResolvedName::UnknownName => {}
                ResolvedName::ConstructorName(_, ds) => {
                    if !ds.iter().all(|d| crate::scope::base::is_con_name(d.kind).is_some()) {
                        return Err(clash(ClashingWith::AbstractName(Box::new(ds.head().clone()))));
                    }
                }
                ResolvedName::DefinedName(_, d, _) => {
                    return Err(clash(ClashingWith::AbstractName(Box::new((**d).clone()))));
                }
                ResolvedName::FieldName(ds) | ResolvedName::PatternSynResName(ds) => {
                    return Err(clash(ClashingWith::AbstractName(Box::new(ds.head().clone()))));
                }
                ResolvedName::VarName { var, .. } => {
                    return Err(clash(ClashingWith::QName(Box::new((**var).clone().qualify_()))));
                }
            }
        }
        let aname = AbstractName {
            name: c2.clone(),
            kind: KindOfName::QuotableName,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::default(),
        };
        let ns = local_name_space(acc);
        let add_name = |sm: &mut Self| {
            let (c, aname) = (c.clone(), aname.clone());
            sm.modify_current_scope(|s| s.add_name_to_scope(ns, c, aname));
            sm.recompute_inverse_scope();
        };
        add_name(self);
        self.with_current_module(m.clone(), |sm| add_name(sm));
        Ok(c2)
    }

    /// `addNameToInverseScope`.
    fn add_name_to_inverse_scope(&mut self, kind: KindOfName, x: CName, y: &AbstractName) {
        let y_ = y.name.clone();
        self.scope.in_scope.insert(std::rc::Rc::new(y_.clone()));
        let entry = NameMapEntry::new(
            kind,
            List1::singleton(CQName::QName(x)),
        );
        let id = y_.name.id;
        self.scope.add_to_inverse_name(id, entry);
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
        let (adir, s, problems, abs_dir) =
            crate::scope::base::apply_import_directive_abstract(dir, scope);
        self.last_abstract_directive = Some(abs_dir);
        for p in problems {
            match p {
                // Fatal.
                // `setCurrentRange yss $ typeError $
                // RepeatedNamesInImportDirective yss` (`Scope/Monad.hs:859`):
                // every occurrence of every repeated name.
                ImportDirectiveProblem::RepeatedNamesInImportDirective(ref yss) => {
                    let r = crate::position::fuse_ranges(
                        yss.iter().flat_map(|ys| ys.iter().map(HasRange::range)),
                    );
                    return Err(ScopeError::BadImportDirective(r, Box::new(p)));
                }
                // `typeError $ DuplicateImports m dup` (`Scope/Monad.hs:921`),
                // at `envRange`: the `open` or `import` statement.
                ImportDirectiveProblem::DuplicateImports(_) => {
                    return Err(ScopeError::BadImportDirective(
                        self.error_range(&m.range()),
                        Box::new(p),
                    ))
                }
                // Warnings; the offending names have already been dropped.
                ImportDirectiveProblem::ModuleDoesntExport {
                    names_in_scope,
                    modules_in_scope,
                    missing,
                } => {
                    // `setCurrentRange rng $ warning $ ModuleDoesntExport m …`
                    // (`Scope/Monad.hs:889-891`): at the directive's range.
                    let missing_ranges: Vec<Range> = missing.iter().map(HasRange::range).collect();
                    let msg = module_doesnt_export_message(
                        m,
                        names_in_scope,
                        modules_in_scope,
                        missing.into_vec(),
                    );
                    self.warn(ScopeWarning::RenderedDeadcode(
                        dir.range.clone(),
                        "ModuleDoesntExport",
                        msg.into(),
                        missing_ranges,
                    ));
                }
                // `warning . DuplicateUsing` (`Scope/Monad.hs:988`), at
                // `envRange`: the declaration being scope checked.
                // `Pretty/Warning.hs:389`:
                //   fsep $ pwords "Duplicates in `using` directive:" ++ map pretty xs
                ImportDirectiveProblem::DuplicateUsing(xs) => {
                    let msg = std::iter::once("Duplicates in `using` directive:".to_owned())
                        .chain(xs.iter().map(pretty_imported_name))
                        .collect::<Vec<_>>()
                        .join(" ");
                    let r = self.call_range();
                    let xs = xs.iter().map(HasRange::range).collect();
                    self.warn(ScopeWarning::RenderedDeadcode(r, "DuplicateUsing", msg.into(), xs));
                }
                // `warning . UselessHiding` (`Scope/Monad.hs:999`), at
                // `envRange`.  `Pretty/Warning.hs:293-295`:
                //   fwords "Ignoring names in `hiding' directive:"
                //   <?> fsep (punctuate ";" $ fmap pretty xs)
                ImportDirectiveProblem::UselessHiding(xs) => {
                    let names = xs
                        .iter()
                        .map(pretty_imported_name)
                        .collect::<Vec<_>>()
                        .join("; ");
                    let r = self.call_range();
                    self.warn(ScopeWarning::RenderedDeadcode(
                        r,
                        "UselessHiding",
                        format!("Ignoring names in `hiding' directive: {names}").into(),
                        xs.iter().map(HasRange::range).collect(),
                    ));
                }
                // `warning $ ClashesViaRenaming nm xs` (`Scope/Monad.hs:928-931`),
                // at `envRange`.  `Pretty/Warning.hs:271-275`:
                //   fsep $ concat
                //     [ [ case nm of NameNotModule -> "Name"; ModuleNotName -> "Module" ]
                //     , pwords "clashes introduced by `renaming':"
                //     , map prettyTCM $ Fold.toList xs ]
                ImportDirectiveProblem::ClashesViaRenaming(nm, xs) => {
                    let what = match nm {
                        crate::scope::base::NameOrModule::NameNotModule => "Name",
                        crate::scope::base::NameOrModule::ModuleNotName => "Module",
                    };
                    let msg = [what.to_owned(), "clashes introduced by `renaming':".to_owned()]
                        .into_iter()
                        .chain(xs.iter().map(ToString::to_string))
                        .collect::<Vec<_>>()
                        .join(" ");
                    let r = self.call_range();
                    let xs = xs.iter().map(HasRange::range).collect();
                    self.warn(ScopeWarning::RenderedDeadcode(r, "ClashesViaRenaming", msg.into(), xs));
                }
                p => self.warn(ScopeWarning::ImportDirective(Box::new(p))),
            }
        }
        Ok((adir, s))
    }

    /// The abstract directive of the last `apply_import_directive_m` (through
    /// `open_module` or directly): upstream's `adir`.
    pub fn take_abstract_directive(&mut self) -> Option<crate::abstract_syntax::ImportDirective> {
        self.last_abstract_directive.take()
    }

    /// `envRange` as `traceCall (ScopeCheckDeclaration d)` leaves it: the
    /// range of the declaration whose frame is live, or `noRange` outside
    /// every declaration.  Upstream's `traceCall` sets `envRange` to the
    /// call's range whenever that is non-empty; this port keeps the frame and
    /// not the range, so the range is read back off the frame.
    pub fn call_range(&self) -> Range {
        match self.current_call.as_deref() {
            Some(ScopeCall::Declaration(ds)) => {
                crate::position::fuse_ranges(ds.iter().map(HasRange::range))
            }
            Some(ScopeCall::Expr(e)) => e.range(),
            Some(ScopeCall::LHS(_, p)) => p.range(),
            None => self.env.range.clone(),
        }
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
            s.in_scope_because(move |w| WhyInScope::Opened(cm2.clone(), std::rc::Rc::new(w)))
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
                    self.error_range(&x.range()),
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
                    self.error_range(&v[n - 2].name.range()),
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
    ///
    /// # Sharing
    ///
    /// Upstream's `Map.filterWithKey` hands back the *same* map when the
    /// predicate keeps every key (`ptrEq` on both subtrees), so stripping a
    /// module with no `_` in it costs nothing and leaves it shared with every
    /// other `ScopeInfo` that holds it.  Rebuilding the maps instead (an
    /// `into_iter().filter().collect()` per name space, for every module of
    /// the cone, at every module application) gave each importing module a
    /// private copy of the whole cone's scopes, which the import cache then
    /// kept: about 50 MB per `open R r` in a large cone, and most of the front
    /// end's peak on `Cubical.Data.Int`.  So a module, and a map, with no
    /// no-name key is left exactly as it is; the result is equal either way.
    pub fn strip_no_names(&mut self) {
        fn has_no_name(s: &Scope) -> bool {
            s.name_spaces.iter().any(|ns| {
                ns.names.keys().any(|x| x.is_no_name())
                    || ns.modules.keys().any(|x| x.is_no_name())
            })
        }
        let ms: Vec<ModuleName> = self
            .scope
            .modules
            .iter()
            .filter(|(_, s)| has_no_name(s))
            .map(|(m, _)| m.clone())
            .collect();
        for m in ms {
            self.modify_named_scope(&m, |s| {
                s.map_scope_(
                    |names| {
                        if names.keys().any(|x| x.is_no_name()) {
                            names.into_iter().filter(|(x, _)| !x.is_no_name()).collect()
                        } else {
                            names
                        }
                    },
                    |mods| {
                        if mods.keys().any(|x| x.is_no_name()) {
                            mods.into_iter().filter(|(x, _)| !x.is_no_name()).collect()
                        } else {
                            mods
                        }
                    },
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
        let s = s.in_scope_because(move |w| WhyInScope::Applied(oldc.clone(), std::rc::Rc::new(w)));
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
        // `addName x y = modify $ \ i -> i { memoNames = Map.insertWith (<>) x
        // (pure y) (memoNames i) }`: `insertWith f k new` stores `f new old`,
        // so the newest copy goes at the **front**. That order is load-bearing:
        // `copyName = List1.head`, so a data type's copied `dataCons` (and a
        // record's `recConHead`) name the *latest* copy of the constructor.
        // For `open Param Nat` that is `_.Data.mkData` (made when the `Data`
        // module is copied, after the names), not `_.mkData`, which is what
        // `getDefinition` then reflects (`Succeed/Issue7182`). Appending
        // here made `conOf Data ≡ quote mkData` provable by `refl`, which
        // agda refutes (`scripts/reflect-copy-oracle.sh`).
        match memo.names.get_mut(x) {
            Some(ys) => {
                let old = std::mem::replace(ys, List1::singleton(y.clone()));
                *ys = List1::cons(y.clone(), old.into_vec());
            }
            None => {
                memo.names.insert(x.clone(), List1::singleton(y.clone()));
            }
        }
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
                    scope: self.snapshot(),
                    decls: ds,
                },
            ))
        })
    }

    /// The scope to record in an annotation (`ScopedDecl`, `ScopedExpr`,
    /// `MetaInfo`): `getScope`.
    ///
    /// # Slim snapshots, and why they are the memory of an import cone
    ///
    /// Upstream records the whole `ScopeInfo` and lets laziness and sharing
    /// make that free.  Here a snapshot is a clone, and although the big maps
    /// are persistent, every *version* of `_scopeModules` the scope checker
    /// passes through is retained by the annotations taken at it — and an
    /// `im::OrdMap` version costs whole 64-slot nodes of inline `Scope`s.  On
    /// `Cubical.Data.Int` the abstract syntax of the import cone held 1.45 GB
    /// of 1.8 GB, almost all of it those versions.
    ///
    /// The type checker reads two fields of an annotation: `in_scope`
    /// (`setScope` for instance search's `isNameInScope`) and `current`.
    /// With [`ScopeOptions::slim_snapshots`] (which the driver sets for every
    /// module; no reader past the scope checker looks further) the snapshot
    /// keeps those two and shares an empty everything-else.
    ///
    /// # Printing in the scope of a slim annotation
    ///
    /// A warning is printed in the scope it is raised in (`warning'_`,
    /// `TypeChecking/Warnings.hs:100`), and that needs the whole scope.
    /// Every snapshot is numbered ([`ScopeInfo::serial`]), in the order the
    /// scope checker takes them, which depends on the module's text and its
    /// imports' scopes and on nothing else.  A scope check of the same module
    /// with [`ScopeM::collect_snapshots`] on therefore takes the same
    /// snapshots under the same numbers, and hands each back whole: the
    /// driver runs one, on demand, the first time a warning of the module
    /// names something (`agda_tc::warning_pretty`).  A module that prints no
    /// such warning, which is nearly every module, pays one counter.
    #[must_use]
    pub fn snapshot(&self) -> ScopeInfo {
        let serial = self.snapshots.get() + 1;
        self.snapshots.set(serial);
        if let Some(whole) = self.collected.borrow_mut().as_mut() {
            let mut s = self.scope.for_printing();
            s.serial = serial;
            whole.push(std::rc::Rc::new(s));
        }
        if !self.options.slim_snapshots || self.full_snapshots > 0 {
            let mut s = self.scope.clone();
            s.serial = serial;
            return s;
        }
        thread_local! {
            static EMPTY: ScopeInfo = ScopeInfo::empty();
        }
        // The in-scope set is left a thunk, as upstream's is (`getScope` takes
        // the lazy field): forced when the type checker first asks
        // `isNameInScope` under this annotation, and usually never.  Forcing
        // it here cost one walk of every name in scope per annotated
        // declaration, which is quadratic in a file of many imports (one
        // annotation each): 51% of a load of all of TypeTopology.  The
        // unforced thunk does capture the scope stack, so an annotation keeps
        // that version of `_scopeModules` alive; that was the reason to force,
        // and it no longer costs much, since an import's declarations are
        // dropped once it is checked (`crate::typecheck::ConeCheck`, upstream's
        // `createInterfaceIsolated`).  Forcing earlier or later computes the
        // same set.
        EMPTY.with(|e| ScopeInfo {
            current: self.scope.current.clone(),
            in_scope: self.scope.in_scope.clone(),
            serial,
            ..e.clone()
        })
    }

    /// Keep, from here on, every [`ScopeM::snapshot`] whole as well (minus
    /// its fixities, `ScopeInfo::for_printing`), for
    /// [`ScopeM::take_collected_snapshots`].
    pub fn collect_snapshots(&mut self) {
        *self.collected.get_mut() = Some(Vec::new());
    }

    /// The snapshots kept since [`ScopeM::collect_snapshots`]: the one
    /// numbered `n` is at `n - 1`, if collecting began before the first.
    pub fn take_collected_snapshots(&mut self) -> Option<Vec<std::rc::Rc<ScopeInfo>>> {
        self.collected.get_mut().take()
    }

    /// `annotateExpr`.
    pub fn annotate_expr(
        &self,
        e: crate::abstract_syntax::Expr,
    ) -> crate::abstract_syntax::Expr {
        crate::abstract_syntax::Expr::ScopedExpr(Box::new(
            crate::abstract_syntax::expr::ScopedExpr {
                scope: self.snapshot(),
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

/// `Agda.Utils.AssocList.insert` (`Utils/AssocList.hs:49-50`):
///
/// ```haskell
/// insert k v = ((k,v) :)
/// ```
///
/// A plain cons: an older binding of `k` stays in the list, behind the new
/// one.  Lookups take the first match, so they see the newest binding either
/// way; what the cons preserves is the *length* and the *prefix*, which
/// `checkNoShadowing` reads (`dropEnd (length old) new` is "the names bound
/// since `old`").  This used to overwrite the old slot in place, which made a
/// repeated name — `λ x x → x`, `(A A : Set) → Set` — invisible to
/// `ShadowingInTelescope`.
fn assoc_insert<V>(mut xs: Vec<(CName, V)>, k: CName, v: V) -> Vec<(CName, V)> {
    let mut ys = Vec::with_capacity(xs.len() + 1);
    ys.push((k, v));
    ys.append(&mut xs);
    ys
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

/* -------------------------------------------------------------------------- */
/* Rendering the import-directive warnings (Pretty/Warning.hs)                */
/* -------------------------------------------------------------------------- */

/// `instance Pretty ImportedName`: `x`, or `module x`.
pub fn pretty_imported_name(x: &crate::concrete::ImportedName) -> String {
    use crate::common::ImportedName as I;
    match x {
        I::ImportedName(n) => n.to_string(),
        I::ImportedModule(m) => format!("module {m}"),
    }
}

/// `Agda.Utils.List.editDistance`: plain Levenshtein distance (insert,
/// delete, substitute; no transposition), over characters.
fn edit_distance(a: &[char], b: &[char]) -> usize {
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            cur[j + 1] = if ca == cb {
                prev[j]
            } else {
                1 + prev[j + 1].min(cur[j]).min(prev[j])
            };
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

/// `didYouMean inscope canon x` (`Pretty/Warning.hs:882-898`), the
/// candidate list only:
///
/// ```haskell
/// strip     = map toLower . filter (/= '_') . prettyShow
/// maxDist n = div n 3
/// close a b = editDistance a b <= maxDist (length a)
/// ys        = map prettyShow $ filter (close (strip $ canon x) . strip . C.unqualify) inscope
/// ```
///
/// `inscope` is in `Map.keys` order, i.e. sorted.
fn did_you_mean(inscope: &[CName], x: &CName) -> Option<crate::common::pretty::Doc> {
    let mut sorted: Vec<&CName> = inscope.iter().collect();
    sorted.sort();
    did_you_mean_doc(did_you_mean_candidates(
        sorted.into_iter().map(|y| {
            let s = y.to_string();
            (s.clone(), s)
        }),
        &x.to_string(),
    ))
}

/// `didYouMean`'s document:
///
/// ```haskell
/// sep [ "did you mean"
///     , nest 2 (vcat $ punctuate " or" $ map (\ y -> text $ "'" ++ y ++ "'") ys) <> "?" ]
/// ```
fn did_you_mean_doc(ys: Vec<String>) -> Option<crate::common::pretty::Doc> {
    use crate::common::pretty::{nest, punctuate, sep, text, vcat};
    if ys.is_empty() {
        return None;
    }
    let alts = vcat(punctuate(text(" or"), ys.into_iter().map(|y| text(format!("'{y}'")))));
    Some(sep([text("did you mean"), nest(2, alts.beside(text("?")))]))
}

/// [`did_you_mean`] over already-rendered candidates, in the order given:
/// each is `(prettyShow (C.unqualify y), prettyShow y)`, and `x` is
/// `prettyShow (canon x)`.

/* -------------------------------------------------------------------------- */
/* Local variables' binding sites                                             */
/* -------------------------------------------------------------------------- */

// A local variable's `A.Name` carries its binding site (`nameBindingSite`),
// and upstream's type checker keeps that very `Name` in the context
// (`addContext (x, dom)`), so a printed context variable is annotated with
// it (`nameAspects`, `AbstractToConcrete.hs:806`).  This port's context
// keeps the name's id only (`VarEntry::Bound`), so the scope checker notes
// each local's site here, by id, for the printers.

fn local_binding_sites() -> std::sync::MutexGuard<'static, std::collections::HashMap<NameId, Range>> {
    static SITES: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<NameId, Range>>> =
        std::sync::OnceLock::new();
    SITES.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// Note `x`'s binding site, for [`local_binding_site`].
pub fn note_local_binding_site(x: &Name) {
    if !x.binding_site.is_none() {
        local_binding_sites().insert(x.id, x.binding_site.clone());
    }
}

/// The binding site of the local variable `id`, if the scope checker bound
/// it ([`ScopeM::bind_variable`], [`ScopeM::bind_vars_to_bind`]).
pub fn local_binding_site(id: NameId) -> Option<Range> {
    local_binding_sites().get(&id).cloned()
}

/// Forget every noted site: a new load scope checks its modules afresh.
pub fn clear_local_binding_sites() {
    local_binding_sites().clear();
    not_in_scope_binders().clear();
    unknown_site_binders().clear();
}

fn unknown_site_binders() -> std::sync::MutexGuard<'static, std::collections::HashSet<NameId>> {
    static IDS: std::sync::OnceLock<std::sync::Mutex<std::collections::HashSet<NameId>>> =
        std::sync::OnceLock::new();
    IDS.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// Note that the context variable `id`, which the elaborator bound under a
/// source name (so upstream's `Name` carries its binding site), was printed
/// without a binding site this port knows, for [`is_unknown_site_binder`].
pub fn note_unknown_site_binder(id: NameId) {
    unknown_site_binders().insert(id);
}

/// Was `id` noted by [`note_unknown_site_binder`]?
pub fn is_unknown_site_binder(id: NameId) -> bool {
    unknown_site_binders().contains(&id)
}

fn not_in_scope_binders() -> std::sync::MutexGuard<'static, std::collections::HashSet<NameId>> {
    static IDS: std::sync::OnceLock<std::sync::Mutex<std::collections::HashSet<NameId>>> =
        std::sync::OnceLock::new();
    IDS.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// Note that the variable `id` was bound by the type checker under a name
/// no source name refers to (upstream's `setNotInScope <$> freshName_ s`),
/// for [`is_not_in_scope_binder`].
pub fn note_not_in_scope_binder(id: NameId) {
    not_in_scope_binders().insert(id);
}

/// Was `id` noted by [`note_not_in_scope_binder`]?
pub fn is_not_in_scope_binder(id: NameId) -> bool {
    not_in_scope_binders().contains(&id)
}

#[cfg(test)]
fn did_you_mean_strs(
    inscope: impl Iterator<Item = (String, String)>,
    x: &str,
) -> Option<String> {
    let ys = did_you_mean_candidates(inscope, x);
    if ys.is_empty() {
        return None;
    }
    let ys: Vec<String> = ys.into_iter().map(|y| format!("'{y}'")).collect();
    Some(format!("did you mean {}?", ys.join(" or ")))
}

/// [`did_you_mean`]'s candidate list, `ys`, unquoted.
fn did_you_mean_candidates(
    inscope: impl Iterator<Item = (String, String)>,
    x: &str,
) -> Vec<String> {
    let strip = |s: &str| -> Vec<char> {
        s.chars()
            .filter(|&c| c != '_')
            .flat_map(char::to_lowercase)
            .collect()
    };
    let a = strip(x);
    let max = a.len() / 3;
    inscope
        .filter(|(u, _)| edit_distance(&a, &strip(u)) <= max)
        .map(|(_, y)| y)
        .collect()
}

/// `prettyWarning (NotInScopeW x)` (`Pretty/Warning.hs:673-689`):
///
/// ```haskell
/// vcat [ fsep $ pwords "Not in scope:"
///      , do inscope <- Set.toList . concreteNamesInScope <$> getScope
///           prettyNotInScopeNames True (suggestion inscope) $ singleton x ]
///   where
///   suggestion inscope x = nest 2 $ par $ concat
///     [ [ "did you forget space around the ':'?"  | ':' `elem` s ]
///     , [ "did you forget space around the '->'?" | "->" `List.isInfixOf` s ]
///     , maybeToList $ didYouMean inscope C.unqualify x ]
/// ```
///
/// with `prettyNotInScopeNames True` printing `x`, `"at" <+> range`, and the
/// suggestion on one `fsep`.
impl ScopeError {
    /// A one-line summary, for this port's own `unimplemented:` lines (which
    /// are one line by contract); never Agda's rendering.
    pub fn summary(&self) -> String {
        match self {
            ScopeError::NotInScope(q, _) => format!("Not in scope: {q}"),
            e => e.to_string(),
        }
    }
}

impl ScopeM<'_> {
    /// `notInScopeError x`: the error, with its body rendered against the
    /// scope it is thrown in (see [`ScopeError::NotInScope`]).
    pub fn not_in_scope(&self, x: CQName) -> ScopeError {
        let body = not_in_scope_message(self, &x);
        ScopeError::NotInScope(x, Some(body.into()))
    }
}

pub fn not_in_scope_message(sm: &ScopeM<'_>, x: &CQName) -> String {
    use crate::common::pretty::{fsep, nest, parens, pwords, text, vcat};
    let s = x.to_string();
    let inscope = sm.scope.concrete_names_in_scope();
    let mut sugg: Vec<crate::common::pretty::Doc> = Vec::new();
    if s.contains(':') {
        sugg.push(text("did you forget space around the ':'?"));
    }
    if s.contains("->") {
        sugg.push(text("did you forget space around the '->'?"));
    }
    let unqualified = x.unqualify().to_string();
    if let Some(d) = did_you_mean_doc(did_you_mean_candidates(
        inscope
            .iter()
            .map(|y| (y.unqualify().to_string(), y.to_string())),
        &unqualified,
    )) {
        sugg.push(d);
    }
    // `par [] = empty; par [d] = parens d; par ds = parens $ vcat ds`.
    let par = match sugg.len() {
        0 => crate::common::pretty::empty(),
        1 => parens(sugg.pop().expect("one")),
        _ => parens(vcat(sugg)),
    };
    // `prettyNotInScopeNames True suggestion [x]`.
    // `"at" <+> prettyTCM (getRange x)`.
    let at = if x.range().to_string().is_empty() {
        text("")
    } else {
        crate::common::pretty::Pretty::pretty(&x.range())
    };
    let name = fsep([text(&s), text("at").beside_sp(at), nest(2, par)]);
    crate::common::pretty::render_noted(&vcat([fsep(pwords("Not in scope:")), nest(2, name)]))
}

/// `prettyWarning (ModuleDoesntExport m names modules xs)`
/// (`Pretty/Warning.hs:377-387`):
///
/// ```haskell
/// vcat
///   [ fsep $ pwords "The module" ++ [pretty m] ++ pwords "doesn't export the following:"
///   , prettyNotInScopeNames False (suggestion names)   ys
///   , prettyNotInScopeNames False (suggestion modules) ms
///   ]
///   where suggestion zs = maybe empty parens . didYouMean (map C.QName zs) fromImportedName
/// ```
///
/// and `prettyNotInScopeNames False` is `nest 2 $ vcat` of `fsep [pretty x,
/// suggestion x]`, one line per name.
fn module_doesnt_export_message(
    m: &CQName,
    names_in_scope: Vec<CName>,
    modules_in_scope: Vec<CName>,
    missing: Vec<crate::concrete::ImportedName>,
) -> String {
    use crate::common::pretty::{fsep, nest, parens, pwords, render, text, vcat};
    let mut head = pwords("The module");
    head.push(text(m.to_string()));
    head.extend(pwords("doesn't export the following:"));
    let mut out = vec![fsep(head)];
    let (ys, ms): (Vec<_>, Vec<_>) =
        missing.into_iter().partition(|x| matches!(x, crate::common::ImportedName::ImportedName(_)));
    for (xs, inscope) in [(ys, &names_in_scope), (ms, &modules_in_scope)] {
        // `prettyNotInScopeNames False suggestion xs`.
        let lines = xs.into_iter().map(|x| {
            let n = crate::common::from_imported_name(x.clone());
            let sugg = did_you_mean(inscope, &n).map_or_else(crate::common::pretty::empty, parens);
            fsep([text(pretty_imported_name(&x)), sugg])
        });
        out.push(nest(2, vcat(lines)));
    }
    render(&vcat(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::Null;
    use crate::concrete::name::simple_name;

    /// `editDistance` is plain Levenshtein: a transposition costs two.
    #[test]
    fn edit_distance_is_levenshtein() {
        let c = |s: &str| s.chars().collect::<Vec<_>>();
        assert_eq!(edit_distance(&c("kitten"), &c("sitting")), 3);
        assert_eq!(edit_distance(&c("ab"), &c("ba")), 2);
        assert_eq!(edit_distance(&c(""), &c("abc")), 3);
    }

    /// `didYouMean`'s `close`: case and underscores are ignored, and the
    /// budget is a third of the *misspelled* name's length
    /// (`test/Succeed/Issue4486.warn`: `θ` suggests `Θ`, `Bananas` `Ananas`).
    #[test]
    fn did_you_mean_matches_upstream_examples() {
        let pair = |s: &str| (s.to_owned(), s.to_owned());
        assert_eq!(
            did_you_mean_strs(["Θ", "Foo"].into_iter().map(pair), "θ").as_deref(),
            Some("did you mean 'Θ'?")
        );
        assert_eq!(
            did_you_mean_strs(["Ananas"].into_iter().map(pair), "Bananas").as_deref(),
            Some("did you mean 'Ananas'?")
        );
        assert_eq!(did_you_mean_strs(["xyz"].into_iter().map(pair), "abc"), None);
        assert_eq!(
            did_you_mean_strs(["_+_", "_*_"].into_iter().map(pair), "+").as_deref(),
            Some("did you mean '_+_'?")
        );
        assert_eq!(
            did_you_mean_strs(["Foo", "fOO", "Bar"].into_iter().map(pair), "foo").as_deref(),
            Some("did you mean 'Foo' or 'fOO'?")
        );
    }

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
            Err(ScopeError::NoSuchModule(..))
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
