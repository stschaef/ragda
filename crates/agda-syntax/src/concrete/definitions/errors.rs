//! Mirrors `Agda.Syntax.Concrete.Definitions.Errors`: the errors and warnings
//! that the declaration nicifier can produce.
//!
//! This module is, in effect, a specification: roughly a hundred golden `.err`
//! files in `test/Fail` compare the rendered text of these messages byte for
//! byte, so the word sequences below are transcribed verbatim from upstream and
//! must not be "improved".
//!
//! # Deviation from the Haskell original
//!
//! * `DeclarationException'` and `DeclarationWarning'` become
//!   [`DeclarationException_`] and [`DeclarationWarning_`], following the
//!   `Fixity'` -> `Fixity_` convention of the naming table.
//! * Upstream stores an `Agda.Utils.CallStack` (the Haskell `HasCallStack`
//!   stack) to say *where in the compiler* an error was raised.  Here that is a
//!   `&'static core::panic::Location`, captured with `#[track_caller]`.  It is
//!   16 bytes and needs no allocation, against a boxed list of frames upstream,
//!   and it carries the same information that the `--verbose` output prints
//!   (file, line, column of the raising site).
//! * `declarationWarningName` returns a `WarningName`, from
//!   `Agda.Interaction.Options.Warnings`, which is in the `agda-driver` crate
//!   and is not ported yet.  Here it returns the warning's name as a
//!   `&'static str` — that is exactly what the `-W[no]...` rendering shows —
//!   and should become the enum when that module lands.
//! * The `Pretty` instances are `pretty()` methods returning a
//!   [`Doc`](crate::common::pretty::Doc), plus `Display` impls that render at
//!   Agda's default style.  `pwords`/`fwords`/`twords` and `PrintRange` from
//!   `Agda.Syntax.Common.Pretty` are re-created privately at the bottom of this
//!   file; when `crate::common::pretty` exports them they should be deleted in
//!   favour of the shared ones.

use crate::common::pretty::{self, Doc, Pretty, fwords, pwords};
use crate::common::{
    ArgInfo, DataOrRecord_, IsBool, KwRange, LensModality, Modality, TerminationCheck,
};
use crate::concrete::definitions::types::{
    DataRecOrFun, KindOfBlock, NiceDeclaration, decl_name,
};
use crate::concrete::name::Name;
use crate::concrete::{List2, Pattern, Pragma, Set1, LHS};
use crate::position::{HasRange, Range};
use agda_utils::List1;
use core::panic::Location;
use std::fmt;

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// Exception with internal source code callstack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclarationException {
    /// `deLocation`.  See the module-level deviation note.
    pub location: &'static Location<'static>,
    /// `deException`.
    pub exception: DeclarationException_,
}

impl DeclarationException {
    /// Build an exception, recording the caller as its location.
    #[track_caller]
    pub fn new(exception: DeclarationException_) -> Self {
        DeclarationException {
            location: Location::caller(),
            exception,
        }
    }
}

/// The exception type, `DeclarationException'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclarationException_ {
    MultipleEllipses(Box<Pattern>),
    /// The [`Range`] is the range of the previous definition.
    DuplicateDefinition(Name, Range),
    /// The first [`Range`] is the range of the current declaration of `_`; the
    /// second is that of the previous declaration of `_`.
    DuplicateAnonDeclaration(Range, Range),
    MissingWithClauses(Name, Box<LHS>),
    WrongDefinition(Name, DataRecOrFun, DataRecOrFun),
    WrongContentBlock(KindOfBlock, Range),
    /// In a mutual block, a clause could belong to any of the >= 2 type
    /// signatures.
    AmbiguousFunClauses(Box<LHS>, List1<Name>),
    /// In an interleaved mutual block, a constructor could belong to any of the
    /// data signatures.
    AmbiguousConstructor(Range, Name, Vec<Name>),
    /// In a mutual block, all or none need a `MEASURE` pragma.  The [`Range`] is
    /// that of the offending pragma or of the mutual block.
    InvalidMeasureMutual(Range),
    UnquoteDefRequiresSignature(List1<Name>),
    BadMacroDef(Box<NiceDeclaration>),
    /// An `unfolding` declaration was not the first declaration contained in an
    /// `opaque` block.
    UnfoldingOutsideOpaque(KwRange),
    /// `opaque` block nested in a `mutual` block.  This can never happen, even
    /// with reordering.  The [`KwRange`] is that of the `opaque` keyword.
    OpaqueInMutual(KwRange),
    /// A declaration that breaks an implicit mutual block (named by the
    /// [`String`]) was present while the given lone type signatures were still
    /// without their definitions.
    DisallowedInterleavedMutual(KwRange, String, List1<Name>),
}

impl DeclarationException_ {
    /// `declarationExceptionString`: the name of the error.
    pub fn name(&self) -> &'static str {
        use DeclarationException_::*;
        match self {
            MultipleEllipses(..) => "MultipleEllipses",
            DuplicateDefinition(..) => "DuplicateDefinition",
            DuplicateAnonDeclaration(..) => "DuplicateAnonDeclaration",
            MissingWithClauses(..) => "MissingWithClauses",
            WrongDefinition(..) => "WrongDefinition",
            WrongContentBlock(..) => "WrongContentBlock",
            AmbiguousFunClauses(..) => "AmbiguousFunClauses",
            AmbiguousConstructor(..) => "AmbiguousConstructor",
            InvalidMeasureMutual(..) => "InvalidMeasureMutual",
            UnquoteDefRequiresSignature(..) => "UnquoteDefRequiresSignature",
            BadMacroDef(..) => "BadMacroDef",
            UnfoldingOutsideOpaque(..) => "UnfoldingOutsideOpaque",
            OpaqueInMutual(..) => "OpaqueInMutual",
            DisallowedInterleavedMutual(..) => "DisallowedInterleavedMutual",
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Warnings                                                                   */
/* -------------------------------------------------------------------------- */

/// Warning with internal source code callstack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclarationWarning {
    /// `dwLocation`.
    pub location: &'static Location<'static>,
    /// `dwWarning`.
    pub warning: DeclarationWarning_,
}

impl DeclarationWarning {
    /// Build a warning, recording the caller as its location.
    #[track_caller]
    pub fn new(warning: DeclarationWarning_) -> Self {
        DeclarationWarning {
            location: Location::caller(),
            warning,
        }
    }

    /// `declarationWarningName`.
    pub fn name(&self) -> &'static str {
        self.warning.name()
    }

    /// `unsafeDeclarationWarning`.
    pub fn is_unsafe(&self) -> bool {
        self.warning.is_unsafe()
    }
}

/// Non-fatal errors encountered in the nicifier, `DeclarationWarning'`.
///
/// Kept in upstream's (mostly alphabetical) order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclarationWarning_ {
    /// The modality of the clause (second [`ArgInfo`], range of the warning) is
    /// different from the modality of the type signature (first [`ArgInfo`]).
    DivergentModalityInClause(Box<ArgInfo>, Box<ArgInfo>),
    /// Empty `abstract` block.
    EmptyAbstract(KwRange),
    /// Empty `data _ where` block.
    EmptyConstructor(KwRange),
    /// Empty `field` block.
    EmptyField(KwRange),
    /// Empty `variable` block.
    EmptyGeneralize(KwRange),
    /// Empty `instance` block.
    EmptyInstance(KwRange),
    /// Empty `macro` block.
    EmptyMacro(KwRange),
    /// Empty `mutual` block.
    EmptyMutual(KwRange),
    /// Empty `postulate` block.
    EmptyPostulate(KwRange),
    /// Empty `private` block.
    EmptyPrivate(KwRange),
    /// Empty `primitive` block.
    EmptyPrimitive(KwRange),
    /// `POLARITY` pragma without any polarities.
    EmptyPolarityPragma(Range),
    /// A hidden identifier in a `variable` declaration.  Hiding has no effect
    /// there, as generalized variables are always hidden (or instance
    /// variables).
    HiddenGeneralize(Range),
    /// A `{-# CATCHALL #-}` pragma that does not precede a function clause.
    InvalidCatchallPragma(Range),
    /// Invalid constructor block (not inside an `interleaved mutual` block).
    InvalidConstructorBlock(Range),
    /// A `{-# NON_COVERING #-}` pragma that does not apply to any function.
    InvalidCoverageCheckPragma(Range),
    /// An entry in a data or record definition parameter that is not allowed
    /// here.  Such parameters can only be names with hiding.  The first string
    /// says what is wrong and thus ignored; the second may contain extra
    /// details or clarification.
    InvalidDataOrRecDefParameter(Range, DataOrRecord_, String, String),
    /// An `{-# ETA_EQUALITY #-}` pragma that does not apply to any record type.
    InvalidEtaEqualityPragma(Range),
    /// A `{-# NO_POSITIVITY_CHECK #-}` pragma that does not apply to any data or
    /// record type.
    InvalidNoPositivityCheckPragma(Range),
    /// A `{-# NO_UNIVERSE_CHECK #-}` pragma that does not apply to a data or
    /// record type.
    InvalidNoUniverseCheckPragma(Range),
    /// A `{-# TERMINATING #-}` or `{-# NON_TERMINATING #-}` pragma that does not
    /// apply to any function.
    InvalidTerminationCheckPragma(Range),
    /// A misplaced `tactic` attribute.
    InvalidTacticAttribute(Range),
    /// A misplaced `rewrite` attribute.
    InvalidRewriteAttribute(Range),
    /// A `data` definition without a `data` signature.
    MissingDataDeclaration(Name),
    /// Declarations (e.g. type signatures) without a definition.
    MissingDefinitions(List1<(Name, Range)>),
    NotAllowedInMutual(Range, String),
    /// `private` has no effect on `open (import) public`.  (But the user might
    /// think so.)  The [`Range`] is the range of the `open public` or
    /// `open import public` declaration; the first [`KwRange`] is that of the
    /// `public` keyword, the second that of the `private` keyword.
    OpenImportPrivate(Range, KwRange, KwRange, OpenOrImport),
    /// `abstract` has no effect on `open` or `import`.  (But the user might
    /// think so.)  The [`Range`] is that of the `open` or `import` declaration,
    /// the [`KwRange`] that of the `abstract` keyword.
    OpenImportAbstract(Range, KwRange, OpenOrImport),
    PolarityPragmasButNotPostulates(Set1<Name>),
    /// Pragma `{-# NO_TERMINATION_CHECK #-}` has been replaced by
    /// `{-# TERMINATING #-}` and `{-# NON_TERMINATING #-}`.
    PragmaNoTerminationCheck(Range),
    /// `COMPILE` pragmas are not allowed in safe mode.
    PragmaCompiled(Range),
    /// `INJECTIVE` pragma is unsafe.
    SafeFlagInjective(Range),
    /// `NON_COVERING` pragma is unsafe.
    SafeFlagNoCoverageCheck(Range),
    /// `NO_POSITIVITY_CHECK` pragma is unsafe.
    SafeFlagNoPositivityCheck(Range),
    /// `NO_UNIVERSE_CHECK` pragma is unsafe.
    SafeFlagNoUniverseCheck(Range),
    /// `NON_TERMINATING` pragma is unsafe.
    SafeFlagNonTerminating(Range),
    /// `POLARITY` pragma is unsafe.
    SafeFlagPolarity(Range),
    /// `TERMINATING` pragma is unsafe.
    SafeFlagTerminating(Range),
    ShadowingInTelescope(List1<(Name, List2<Range>)>),
    /// Public mixfix identifiers without a fixity declaration.
    UnknownFixityInMixfixDecl(Set1<Name>),
    UnknownNamesInFixityDecl(Set1<Name>),
    UnknownNamesInPolarityPragmas(Set1<Name>),
    /// `abstract` block with nothing that can (newly) be made abstract.
    UselessAbstract(KwRange),
    /// `instance` block with nothing that can (newly) become an instance.
    UselessInstance(KwRange),
    /// `macro` block with nothing that can (newly) be made macro.
    UselessMacro(KwRange),
    /// `private` block with nothing that can (newly) be made private.
    UselessPrivate(KwRange),
    /// An `import` that is applied to parameters bound by neither `open` nor
    /// `as`.
    UselessImport(Range),
}

/// `open` or `import`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenOrImport {
    /// `open`.
    OpenNotImport,
    /// `import` or `open import`.
    ImportMayOpen,
}

impl OpenOrImport {
    pub const ALL: [OpenOrImport; 2] = [OpenOrImport::OpenNotImport, OpenOrImport::ImportMayOpen];
}

impl DeclarationWarning_ {
    /// `declarationWarningName'`.
    ///
    /// The `WarningName` constructors upstream carry a trailing underscore
    /// (`EmptyAbstract_`), which its `Pretty` instance drops; what is returned
    /// here is the dropped form, i.e. what `-W[no]...` shows.
    pub fn name(&self) -> &'static str {
        use DeclarationWarning_::*;
        match self {
            // Please keep in alphabetical order.
            DivergentModalityInClause(..) => "DivergentModalityInClause",
            EmptyAbstract(..) => "EmptyAbstract",
            EmptyConstructor(..) => "EmptyConstructor",
            EmptyField(..) => "EmptyField",
            EmptyGeneralize(..) => "EmptyGeneralize",
            EmptyInstance(..) => "EmptyInstance",
            EmptyMacro(..) => "EmptyMacro",
            EmptyMutual(..) => "EmptyMutual",
            EmptyPrivate(..) => "EmptyPrivate",
            EmptyPostulate(..) => "EmptyPostulate",
            EmptyPrimitive(..) => "EmptyPrimitive",
            EmptyPolarityPragma(..) => "EmptyPolarityPragma",
            HiddenGeneralize(..) => "HiddenGeneralize",
            InvalidCatchallPragma(..) => "InvalidCatchallPragma",
            InvalidConstructorBlock(..) => "InvalidConstructorBlock",
            InvalidDataOrRecDefParameter(..) => "InvalidDataOrRecDefParameter",
            InvalidEtaEqualityPragma(..) => "InvalidEtaEqualityPragma",
            InvalidNoPositivityCheckPragma(..) => "InvalidNoPositivityCheckPragma",
            InvalidNoUniverseCheckPragma(..) => "InvalidNoUniverseCheckPragma",
            InvalidTerminationCheckPragma(..) => "InvalidTerminationCheckPragma",
            InvalidCoverageCheckPragma(..) => "InvalidCoverageCheckPragma",
            InvalidTacticAttribute(..) => "InvalidTacticAttribute",
            // Upstream maps this one to `MisplacedRewrite_`, not to a name
            // derived from the constructor.
            InvalidRewriteAttribute(..) => "MisplacedRewrite",
            MissingDataDeclaration(..) => "MissingDataDeclaration",
            MissingDefinitions(..) => "MissingDefinitions",
            NotAllowedInMutual(..) => "NotAllowedInMutual",
            OpenImportPrivate(..) => "OpenImportPrivate",
            OpenImportAbstract(..) => "OpenImportAbstract",
            PolarityPragmasButNotPostulates(..) => "PolarityPragmasButNotPostulates",
            PragmaNoTerminationCheck(..) => "PragmaNoTerminationCheck",
            PragmaCompiled(..) => "PragmaCompiled",
            SafeFlagInjective(..) => "SafeFlagInjective",
            SafeFlagNoCoverageCheck(..) => "SafeFlagNoCoverageCheck",
            SafeFlagNoPositivityCheck(..) => "SafeFlagNoPositivityCheck",
            SafeFlagNoUniverseCheck(..) => "SafeFlagNoUniverseCheck",
            SafeFlagNonTerminating(..) => "SafeFlagNonTerminating",
            SafeFlagPolarity(..) => "SafeFlagPolarity",
            SafeFlagTerminating(..) => "SafeFlagTerminating",
            ShadowingInTelescope(..) => "ShadowingInTelescope",
            UnknownFixityInMixfixDecl(..) => "UnknownFixityInMixfixDecl",
            UnknownNamesInFixityDecl(..) => "UnknownNamesInFixityDecl",
            UnknownNamesInPolarityPragmas(..) => "UnknownNamesInPolarityPragmas",
            UselessAbstract(..) => "UselessAbstract",
            UselessImport(..) => "UselessImport",
            UselessInstance(..) => "UselessInstance",
            UselessMacro(..) => "UselessMacro",
            UselessPrivate(..) => "UselessPrivate",
        }
    }

    /// `unsafeDeclarationWarning'`: nicifier warnings turned into errors in
    /// `--safe` mode.
    pub fn is_unsafe(&self) -> bool {
        use DeclarationWarning_::*;
        match self {
            // Please keep in alphabetical order.
            DivergentModalityInClause(..) => false,
            EmptyAbstract(..) => false,
            EmptyConstructor(..) => false,
            EmptyField(..) => false,
            EmptyGeneralize(..) => false,
            EmptyInstance(..) => false,
            EmptyMacro(..) => false,
            EmptyMutual(..) => false,
            EmptyPrivate(..) => false,
            EmptyPostulate(..) => false,
            EmptyPrimitive(..) => false,
            EmptyPolarityPragma(..) => false,
            HiddenGeneralize(..) => false,
            InvalidCatchallPragma(..) => false,
            InvalidConstructorBlock(..) => false,
            InvalidDataOrRecDefParameter(..) => false,
            InvalidEtaEqualityPragma(..) => false,
            InvalidNoPositivityCheckPragma(..) => false,
            InvalidNoUniverseCheckPragma(..) => false,
            InvalidTerminationCheckPragma(..) => false,
            InvalidCoverageCheckPragma(..) => false,
            InvalidTacticAttribute(..) => false,
            InvalidRewriteAttribute(..) => false,
            // not safe
            MissingDataDeclaration(..) => true,
            // not safe but deferred until after typechecking
            MissingDefinitions(..) => false,
            // really safe?
            NotAllowedInMutual(..) => false,
            OpenImportPrivate(..) => false,
            OpenImportAbstract(..) => false,
            PolarityPragmasButNotPostulates(..) => false,
            // not safe
            PragmaNoTerminationCheck(..) => true,
            // not safe
            PragmaCompiled(..) => true,
            SafeFlagInjective(..) => true,
            SafeFlagNoCoverageCheck(..) => true,
            SafeFlagNoPositivityCheck(..) => true,
            SafeFlagNoUniverseCheck(..) => true,
            SafeFlagNonTerminating(..) => true,
            SafeFlagPolarity(..) => true,
            SafeFlagTerminating(..) => true,
            ShadowingInTelescope(..) => false,
            UnknownFixityInMixfixDecl(..) => false,
            UnknownNamesInFixityDecl(..) => false,
            UnknownNamesInPolarityPragmas(..) => false,
            UselessAbstract(..) => false,
            UselessImport(..) => false,
            UselessInstance(..) => false,
            UselessMacro(..) => false,
            UselessPrivate(..) => false,
        }
    }
}

/// `unsafePragma`: pragmas not allowed in `--safe` mode produce an
/// [`DeclarationWarning_::is_unsafe`] warning.
///
/// # Deviation from the Haskell original
///
/// Upstream is generic in a `CMaybe` so that it can be used both at `Maybe` and
/// at a collection; every call site instantiates it at `Maybe`.
pub fn unsafe_pragma(p: &Pragma) -> Option<DeclarationWarning_> {
    use DeclarationWarning_ as W;
    let r = p.range();
    match p {
        Pragma::BuiltinPragma(..) => None,
        Pragma::CatchallPragma(..) => None,
        Pragma::CompilePragma(..) => Some(W::PragmaCompiled(r)),
        Pragma::DisplayPragma(..) => None,
        Pragma::EtaPragma(..) => None,
        Pragma::ForeignPragma(..) => None,
        Pragma::ImpossiblePragma(..) => None,
        Pragma::InjectivePragma(..) => Some(W::SafeFlagInjective(r)),
        Pragma::InjectiveForInferencePragma(..) => None,
        Pragma::InlinePragma(..) => None,
        Pragma::NoCoverageCheckPragma(..) => Some(W::SafeFlagNoCoverageCheck(r)),
        Pragma::NoPositivityCheckPragma(..) => Some(W::SafeFlagNoPositivityCheck(r)),
        Pragma::NoUniverseCheckPragma(..) => Some(W::SafeFlagNoUniverseCheck(r)),
        Pragma::NotProjectionLikePragma(..) => None,
        Pragma::OptionsPragma(..) => None,
        Pragma::PolarityPragma(..) => Some(W::SafeFlagPolarity(r)),
        // `RewritePragma` already requires --rewriting, which is incompatible
        // with --safe.
        Pragma::RewritePragma(..) => None,
        Pragma::StaticPragma(..) => None,
        Pragma::TerminationCheckPragma(_, m) => match **m {
            TerminationCheck::NonTerminating => Some(W::SafeFlagNonTerminating(r)),
            TerminationCheck::Terminating => Some(W::SafeFlagTerminating(r)),
            TerminationCheck::TerminationCheck => None,
            TerminationCheck::TerminationMeasure(..) => None,
            // The `NO_TERMINATION_CHECK` pragma was removed, but still parses.
            // See issue #1763.  The unsafe `PragmaNoTerminationCheck` warning
            // has been thrown already, so we need not throw anything here.
            TerminationCheck::NoTerminationCheck => None,
        },
        Pragma::WarningOnImport(..) => None,
        Pragma::WarningOnUsage(..) => None,
        Pragma::OverlapPragma(..) => None,
    }
}

/* -------------------------------------------------------------------------- */
/* Ranges                                                                     */
/* -------------------------------------------------------------------------- */

impl HasRange for DeclarationException {
    fn range(&self) -> Range {
        self.exception.range()
    }
}

impl HasRange for DeclarationException_ {
    fn range(&self) -> Range {
        use DeclarationException_::*;
        match self {
            MultipleEllipses(d) => d.range(),
            DuplicateDefinition(x, _) => x.range(),
            DuplicateAnonDeclaration(r, _) => r.clone(),
            MissingWithClauses(_, lhs) => lhs.range(),
            WrongDefinition(x, _, _) => x.range(),
            AmbiguousFunClauses(lhs, _) => lhs.range(),
            AmbiguousConstructor(r, _, _) => r.clone(),
            WrongContentBlock(_, r) => r.clone(),
            InvalidMeasureMutual(r) => r.clone(),
            UnquoteDefRequiresSignature(xs) => range_of_names(xs),
            BadMacroDef(d) => d.range(),
            UnfoldingOutsideOpaque(kwr) => kwr.range(),
            OpaqueInMutual(kwr) => kwr.range(),
            DisallowedInterleavedMutual(kwr, _, _) => kwr.range(),
        }
    }
}

impl HasRange for DeclarationWarning {
    fn range(&self) -> Range {
        self.warning.range()
    }
}

impl HasRange for DeclarationWarning_ {
    fn range(&self) -> Range {
        use DeclarationWarning_::*;
        match self {
            DivergentModalityInClause(_, ai) => ai.range(),
            EmptyAbstract(kwr) => kwr.range(),
            EmptyConstructor(kwr) => kwr.range(),
            EmptyField(kwr) => kwr.range(),
            EmptyGeneralize(kwr) => kwr.range(),
            EmptyInstance(kwr) => kwr.range(),
            EmptyMacro(kwr) => kwr.range(),
            EmptyMutual(kwr) => kwr.range(),
            EmptyPostulate(kwr) => kwr.range(),
            EmptyPrimitive(kwr) => kwr.range(),
            EmptyPrivate(kwr) => kwr.range(),
            EmptyPolarityPragma(r) => r.clone(),
            HiddenGeneralize(r) => r.clone(),
            InvalidCatchallPragma(r) => r.clone(),
            InvalidConstructorBlock(r) => r.clone(),
            InvalidCoverageCheckPragma(r) => r.clone(),
            InvalidDataOrRecDefParameter(r, _, _, _) => r.clone(),
            InvalidEtaEqualityPragma(r) => r.clone(),
            InvalidNoPositivityCheckPragma(r) => r.clone(),
            InvalidNoUniverseCheckPragma(r) => r.clone(),
            InvalidTerminationCheckPragma(r) => r.clone(),
            InvalidTacticAttribute(r) => r.clone(),
            InvalidRewriteAttribute(r) => r.clone(),
            MissingDataDeclaration(x) => x.range(),
            MissingDefinitions(xs) => {
                crate::position::fuse_ranges(xs.iter().map(|(x, r)| x.range().fuse(r)))
            }
            NotAllowedInMutual(r, _) => r.clone(),
            OpenImportAbstract(r, _, _) => r.clone(),
            // Note: upstream deliberately uses the `public` keyword range here,
            // not the range of the whole declaration.
            OpenImportPrivate(_, kwr, _, _) => kwr.range(),
            PolarityPragmasButNotPostulates(xs) => range_of_names(xs),
            PragmaCompiled(r) => r.clone(),
            PragmaNoTerminationCheck(r) => r.clone(),
            SafeFlagInjective(r) => r.clone(),
            SafeFlagNoCoverageCheck(r) => r.clone(),
            SafeFlagNoPositivityCheck(r) => r.clone(),
            SafeFlagNoUniverseCheck(r) => r.clone(),
            SafeFlagNonTerminating(r) => r.clone(),
            SafeFlagPolarity(r) => r.clone(),
            SafeFlagTerminating(r) => r.clone(),
            ShadowingInTelescope(ns) => crate::position::fuse_ranges(
                ns.iter()
                    .map(|(x, rs)| x.range().fuse(&crate::position::fuse_ranges(rs.as_slice().iter().cloned()))),
            ),
            UnknownFixityInMixfixDecl(xs) => range_of_names(xs),
            UnknownNamesInFixityDecl(xs) => range_of_names(xs),
            UnknownNamesInPolarityPragmas(xs) => range_of_names(xs),
            UselessAbstract(kwr) => kwr.range(),
            UselessImport(r) => r.clone(),
            UselessInstance(kwr) => kwr.range(),
            UselessMacro(kwr) => kwr.range(),
            UselessPrivate(kwr) => kwr.range(),
        }
    }
}

fn range_of_names(xs: &List1<Name>) -> Range {
    crate::position::fuse_ranges(xs.iter().map(HasRange::range))
}

/* -------------------------------------------------------------------------- */
/* Pretty printing                                                            */
/* -------------------------------------------------------------------------- */

impl DeclarationException_ {
    /// The `Pretty` instance.
    ///
    /// These messages can (should) be terminated by a dot: no error context is
    /// printed after them.
    pub fn pretty(&self) -> Doc {
        use DeclarationException_::*;
        match self {
            MultipleEllipses(p) => fsep_all([
                pwords("Multiple ellipses in left-hand side"),
                vec![pretty_concrete(&**p)],
            ]),
            DuplicateDefinition(x, y) => fsep_all([
                pwords("Duplicate definition of"),
                vec![show(x).beside(pretty::text("."))],
                pwords("Previous definition at"),
                vec![show(y)],
            ]),
            DuplicateAnonDeclaration(_, y) => fsep_all([
                pwords("Duplicate declaration of _."),
                pwords("Previous definition at"),
                vec![show(y)],
            ]),
            MissingWithClauses(x, _lhs) => fsep_all([
                pwords("Missing with-clauses for function"),
                vec![show(x)],
            ]),
            WrongDefinition(x, k, k_) => fsep_all([
                vec![show(x)],
                pwords(&format!(
                    "has been declared as a {}, but is being defined as a {}",
                    k.pretty_string(),
                    k_.pretty_string()
                )),
            ]),
            AmbiguousFunClauses(lhs, xs) => {
                let mut ds = vec![
                    pretty::text("More than one matching type signature for left hand side"),
                    pretty_concrete(&**lhs),
                    pretty::text("Candidates:"),
                ];
                ds.extend(xs.iter().map(|x| pretty::text("-").beside_sp(print_range(x))));
                pretty::vcat(ds)
            }
            AmbiguousConstructor(_, n, ns) => {
                let head = fsep_all([
                    pwords("Could not find a matching data signature for constructor "),
                    vec![show(n)],
                ]);
                let body = if ns.is_empty() {
                    pretty::vcat([pretty::fsep(pwords("There was no candidate."))])
                } else {
                    let mut ds = vec![pretty::fsep(pwords("It could be any of:"))];
                    ds.extend(ns.iter().map(print_range));
                    pretty::vcat(ds)
                };
                pretty::sep([head, body])
            }
            WrongContentBlock(b, _) => pretty::fsep(pwords(match b {
                KindOfBlock::PostulateBlock => {
                    "A `postulate` block can only contain type signatures, possibly under keywords `instance` and `private`"
                }
                KindOfBlock::DataBlock => {
                    "A data definition can only contain type signatures, possibly under keyword instance"
                }
                _ => "Unexpected declaration",
            })),
            InvalidMeasureMutual(_) => pretty::fsep(pwords(
                "In a mutual block, either all functions must have the same (or no) termination checking pragma.",
            )),
            UnquoteDefRequiresSignature(xs) => fsep_all([
                pwords("Missing type signatures for unquoteDef"),
                xs.iter().map(show).collect(),
            ]),
            BadMacroDef(nd) => fsep_all([
                vec![pretty::text(decl_name(nd))],
                pwords("are not allowed in macro blocks"),
            ]),
            UnfoldingOutsideOpaque(_) => pretty::fsep(pwords(
                "Unfolding declarations can only appear as the first declaration immediately contained in an opaque block.",
            )),
            OpaqueInMutual(_) => pretty::fsep(pwords(
                "Opaque blocks can not participate in mutual recursion. If the opaque definitions are to be mutually recursive, move the `mutual` block inside the `opaque` block.",
            )),
            DisallowedInterleavedMutual(_, what, xs) => {
                let mut ds = vec![pretty::fsep(pwords(
                    "The following names are declared, but not accompanied by a definition:",
                ))];
                // Andreas, 2023-09-07, issue #6823: print also the range.
                // Print a bullet list; thus, the plural version of this error
                // message is sufficient.
                ds.extend(xs.iter().map(|x| pretty::text("-").beside_sp(print_range(x))));
                ds.push(fwords(&format!(
                    "Since {what} can not participate in mutual recursion, their definition must be given before this point."
                )));
                pretty::vcat(ds)
            }
        }
    }
}

impl DeclarationWarning_ {
    /// The `Pretty` instance.
    pub fn pretty(&self) -> Doc {
        use DeclarationWarning_::*;
        match self {
            DivergentModalityInClause(sig_info, cl_info) => fsep_all([
                pwords("Ignoring the modality"),
                vec![Pretty::pretty(&modality_of(cl_info))],
                pwords("of the clause that diverges from the declared modality"),
                vec![Pretty::pretty(&modality_of(sig_info))],
                pwords("of the function"),
            ]),

            UnknownNamesInFixityDecl(xs) => fwords(
                "The following names are not declared in the same scope as their syntax or fixity declaration (i.e., either not in scope at all, imported from another module, or declared in a super module):",
            )
            .hang_2(pretty::fsep(xs.iter().map(show))),

            UnknownFixityInMixfixDecl(xs) => {
                fwords("The following mixfix names lack an associated fixity declaration:")
                    .hang_2(pretty::fsep(xs.iter().map(show)))
            }

            UnknownNamesInPolarityPragmas(xs) => fwords(
                "The following names are not declared in the same scope as their polarity pragmas (they could for instance be out of scope, imported from another module, or declared in a super module):",
            )
            .hang_2(pretty::fsep(xs.iter().map(show))),

            MissingDataDeclaration(x) => fsep_all([
                pwords("Data definition"),
                vec![show(x)],
                pwords("misses a data declaration"),
            ]),

            MissingDefinitions(xs) => {
                fwords("The following names are declared but lack a definition:")
                    .hang_2(pretty::fsep(xs.iter().map(|(x, _)| show(x))))
            }

            NotAllowedInMutual(_r, nd) => fsep_all([
                vec![pretty::text(nd)],
                pwords("in mutual blocks are not supported.  Suggestion: get rid of the mutual block by manually ordering declarations"),
            ]),

            PolarityPragmasButNotPostulates(xs) => fwords(
                "Polarity pragmas have been given for the following identifiers which are not postulates:",
            )
            .hang_2(pretty::fsep(xs.iter().map(show))),

            UselessPrivate(_) => pretty::fsep(pwords(
                "Using private here has no effect. Private applies only to declarations that introduce new identifiers into the module, like type signatures except for constructors, and data, record, and module declarations",
            )),

            UselessAbstract(_) => pretty::fsep(pwords(
                "Using abstract here has no effect. Abstract applies to only definitions like data definitions, record type definitions and function clauses.",
            )),

            UselessImport(_) => pretty::fsep(pwords(
                "An import statement with module instantiation is useless without either an `open' keyword or an `as` binding giving a name to the instantiated module.",
            )),

            UselessInstance(_) => pretty::fsep(pwords(
                "Using instance here has no effect. Instance applies only to (function) definitions, constructor declarations and axioms (other than primitives).",
            )),

            UselessMacro(_) => pretty::fsep(pwords(
                "Using a macro block here has no effect. `macro' applies only to function definitions.",
            )),

            EmptyMutual(_) => pretty::fsep(pwords("Empty mutual block.")),
            EmptyConstructor(_) => pretty::fsep(pwords("Empty constructor block.")),
            EmptyAbstract(_) => pretty::fsep(pwords("Empty abstract block.")),
            EmptyPrivate(_) => pretty::fsep(pwords("Empty private block.")),
            EmptyInstance(_) => pretty::fsep(pwords("Empty instance block.")),
            EmptyMacro(_) => pretty::fsep(pwords("Empty macro block.")),
            EmptyPostulate(_) => pretty::fsep(pwords("Empty postulate block.")),
            EmptyGeneralize(_) => pretty::fsep(pwords("Empty variable block.")),
            EmptyPrimitive(_) => pretty::fsep(pwords("Empty primitive block.")),
            EmptyField(_) => pretty::fsep(pwords("Empty field block.")),

            EmptyPolarityPragma(_) => {
                pretty::fsep(pwords("POLARITY pragma without polarities (ignored)."))
            }

            HiddenGeneralize(_) => pretty::fsep(pwords(
                "Declaring a variable as hidden has no effect in a variable block. Generalization never introduces visible arguments.",
            )),

            InvalidDataOrRecDefParameter(_, data_or_rec, what, explanation) => fsep_all([
                vec![pretty::text("Ignoring")],
                twords(what),
                pwords("in"),
                vec![
                    pretty::text(if data_or_rec.to_bool() { "data" } else { "record" }),
                    pretty::text("definition"),
                ],
                twords(explanation),
            ]),

            InvalidTacticAttribute(_) => {
                pretty::fsep(pwords("Ignoring misplaced tactic attribute."))
            }

            InvalidRewriteAttribute(_) => {
                pretty::fsep(pwords("Ignoring misplaced local rewrite attribute."))
            }

            InvalidTerminationCheckPragma(_) => pretty::fsep(pwords(
                "Termination checking pragmas can only precede a function definition or a mutual block (that contains a function definition).",
            )),

            InvalidConstructorBlock(_) => pretty::fsep(pwords(
                "No `data _ where' blocks outside of `interleaved mutual' blocks.",
            )),

            InvalidCoverageCheckPragma(_) => pretty::fsep(pwords(
                "Coverage checking pragmas can only precede a function definition or a mutual block (that contains a function definition).",
            )),

            InvalidNoPositivityCheckPragma(_) => pretty::fsep(pwords(
                "NO_POSITIVITY_CHECKING pragmas can only precede a data/record definition or a mutual block (that contains a data/record definition).",
            )),

            InvalidCatchallPragma(_) => pretty::fsep(pwords(
                "The CATCHALL pragma can only precede a function clause.",
            )),

            InvalidEtaEqualityPragma(_) => pretty::fsep(pwords(
                "The ETA_EQUALITY pragma can only precede a record definition.",
            )),

            InvalidNoUniverseCheckPragma(_) => pretty::fsep(pwords(
                "NO_UNIVERSE_CHECKING pragmas can only precede a data/record definition.",
            )),

            PragmaNoTerminationCheck(_) => pretty::fsep(pwords(
                "Pragma {-# NO_TERMINATION_CHECK #-} has been removed.  To skip the termination check, label your definitions either as {-# TERMINATING #-} or {-# NON_TERMINATING #-}.",
            )),

            PragmaCompiled(_) => {
                pretty::fsep(pwords("COMPILE pragma not allowed in safe mode."))
            }

            OpenImportAbstract(_, _, open_or_import) => fsep_all([
                pwords("`abstract' does not have any effect on"),
                vec![open_or_import.pretty()],
                pwords("so better place this statement outside of the abstract block"),
            ]),

            OpenImportPrivate(_, _, _, _open_or_import) => fsep_all([
                pwords("`private' does not have any effect on"),
                pwords("`open public'"),
                pwords("so better place this statement outside of the private block"),
            ]),

            ShadowingInTelescope(nrs) => {
                fwords("Shadowing in telescope, repeated variable names:")
                    .hang_2(pretty::fsep(nrs.iter().map(|(x, _)| show(x))))
            }

            SafeFlagInjective(_) => unsafe_pragma_msg("INJECTIVE"),
            SafeFlagNoCoverageCheck(_) => unsafe_pragma_msg("NON_COVERING"),
            SafeFlagNoPositivityCheck(_) => unsafe_pragma_msg("NO_POSITIVITY_CHECK"),
            SafeFlagNoUniverseCheck(_) => unsafe_pragma_msg("NO_UNIVERSE_CHECK"),
            SafeFlagNonTerminating(_) => unsafe_pragma_msg("NON_TERMINATING"),
            SafeFlagPolarity(_) => unsafe_pragma_msg("POLARITY"),
            SafeFlagTerminating(_) => unsafe_pragma_msg("TERMINATING"),
        }
    }
}

fn unsafe_pragma_msg(s: &str) -> Doc {
    let mut ds = vec![
        pretty::text("Cannot"),
        pretty::text("use"),
        pretty::text(s),
    ];
    ds.extend(pwords("pragma with safe flag."));
    pretty::fsep(ds)
}

fn modality_of(ai: &ArgInfo) -> Modality {
    ai.get_modality()
}

impl OpenOrImport {
    /// The `Pretty` instance.
    pub fn pretty(self) -> Doc {
        pretty::text(match self {
            OpenOrImport::OpenNotImport => "`open'",
            OpenOrImport::ImportMayOpen => "`import'",
        })
    }
}

impl fmt::Display for OpenOrImport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", pretty::render(&self.pretty()))
    }
}

impl fmt::Display for DeclarationException_ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", pretty::render(&self.pretty()))
    }
}

impl fmt::Display for DeclarationException {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.exception)
    }
}

impl fmt::Display for DeclarationWarning_ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", pretty::render(&self.pretty()))
    }
}

impl fmt::Display for DeclarationWarning {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.warning)
    }
}

impl std::error::Error for DeclarationException {}

/* -------------------------------------------------------------------------- */
/* Local pretty-printing helpers                                              */
/* -------------------------------------------------------------------------- */
//
// `twords` and `PrintRange` from `Agda.Syntax.Common.Pretty` have not been
// exported by the port of that module yet; `pwords`, `fwords` and the layout
// combinators come from there.

/// `twords`, which upstream differs from `pwords` only in taking a `Text`.
fn twords(s: &str) -> Vec<Doc> {
    pwords(s)
}

/// `fsep` of several concatenated word lists, the shape almost every message
/// has upstream (`fsep $ concat [...]`).
fn fsep_all<const N: usize>(dss: [Vec<Doc>; N]) -> Doc {
    pretty::fsep(dss.into_iter().flatten())
}

/// `pretty` for the concrete-syntax nodes whose `Pretty` instances live in
/// `Agda.Syntax.Concrete.Pretty`.
///
/// FIXME(concrete::pretty): that module is not ported yet, so this renders with
/// `Debug` as a placeholder.  The two messages that embed a `Pattern` or an
/// `LHS` — `MultipleEllipses` and `AmbiguousFunClauses` — will not match their
/// golden `.err` files until it is replaced by `Pretty::pretty`.
fn pretty_concrete<T: fmt::Debug + ?Sized>(x: &T) -> Doc {
    pretty::text(format!("{x:?}"))
}

/// `pretty x` for anything whose `Pretty` instance is its `Display` instance.
fn show<T: fmt::Display + ?Sized>(x: &T) -> Doc {
    pretty::text(x.to_string())
}

/// `pretty (PrintRange a)`: `pretty a <+> parens ("at" <+> pretty (getRange a))`.
fn print_range<T: fmt::Display + HasRange>(x: &T) -> Doc {
    show(x).beside_sp(
        pretty::text("(")
            .beside(pretty::text("at").beside_sp(show(&x.range())))
            .beside(pretty::text(")")),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::Null;
    use crate::common::pretty::render;

    fn name(s: &str) -> Name {
        crate::concrete::name::simple_name(s)
    }

    /// The width at which Agda's default style breaks lines: line length 100
    /// with 1.5 ribbons per line, i.e. 66 columns of text.
    #[test]
    fn wrong_content_block_matches_upstream() {
        let e = DeclarationException_::WrongContentBlock(
            KindOfBlock::PostulateBlock,
            Range::None,
        );
        assert_eq!(
            render(&e.pretty()),
            "A `postulate` block can only contain type signatures, possibly\nunder keywords `instance` and `private`"
        );
        assert_eq!(e.name(), "WrongContentBlock");

        let e = DeclarationException_::WrongContentBlock(KindOfBlock::DataBlock, Range::None);
        assert_eq!(
            render(&e.pretty()),
            "A data definition can only contain type signatures, possibly under\nkeyword instance"
        );

        let e = DeclarationException_::WrongContentBlock(KindOfBlock::FieldBlock, Range::None);
        assert_eq!(render(&e.pretty()), "Unexpected declaration");
    }

    #[test]
    fn invalid_measure_mutual_matches_upstream() {
        let e = DeclarationException_::InvalidMeasureMutual(Range::None);
        assert_eq!(
            render(&e.pretty()),
            "In a mutual block, either all functions must have the same (or no)\ntermination checking pragma."
        );
    }

    #[test]
    fn useless_abstract_matches_upstream() {
        let w = DeclarationWarning_::UselessAbstract(KwRange::empty());
        assert_eq!(
            render(&w.pretty()),
            "Using abstract here has no effect. Abstract applies to only\ndefinitions like data definitions, record type definitions and\nfunction clauses."
        );
        assert_eq!(w.name(), "UselessAbstract");
        assert!(!w.is_unsafe());
    }

    #[test]
    fn missing_definitions_hangs_the_name_list() {
        let w = DeclarationWarning_::MissingDefinitions(List1::cons(
            (name("T"), Range::None),
            vec![(name("U"), Range::None)],
        ));
        assert_eq!(
            render(&w.pretty()),
            "The following names are declared but lack a definition: T U"
        );
    }

    #[test]
    fn duplicate_definition_mentions_the_previous_range() {
        let e = DeclarationException_::DuplicateDefinition(name("f"), Range::None);
        assert!(render(&e.pretty()).starts_with("Duplicate definition of f. Previous definition at"));
    }

    #[test]
    fn safe_flags_are_unsafe_and_named() {
        for w in [
            DeclarationWarning_::SafeFlagInjective(Range::None),
            DeclarationWarning_::SafeFlagNoCoverageCheck(Range::None),
            DeclarationWarning_::SafeFlagNoPositivityCheck(Range::None),
            DeclarationWarning_::SafeFlagNoUniverseCheck(Range::None),
            DeclarationWarning_::SafeFlagNonTerminating(Range::None),
            DeclarationWarning_::SafeFlagPolarity(Range::None),
            DeclarationWarning_::SafeFlagTerminating(Range::None),
        ] {
            assert!(w.is_unsafe());
            assert!(render(&w.pretty()).starts_with("Cannot use "));
            assert!(render(&w.pretty()).ends_with(" pragma with safe flag."));
        }
    }

    #[test]
    fn invalid_rewrite_attribute_has_the_odd_warning_name() {
        assert_eq!(
            DeclarationWarning_::InvalidRewriteAttribute(Range::None).name(),
            "MisplacedRewrite"
        );
    }

    #[test]
    fn open_or_import_prints_with_the_upstream_quoting() {
        assert_eq!(OpenOrImport::OpenNotImport.to_string(), "`open'");
        assert_eq!(OpenOrImport::ImportMayOpen.to_string(), "`import'");
    }
}
