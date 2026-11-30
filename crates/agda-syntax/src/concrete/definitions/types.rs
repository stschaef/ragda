//! Mirrors `Agda.Syntax.Concrete.Definitions.Types`: the output type of the
//! nicifier and the bookkeeping types it uses while running.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `NiceDeclaration` is a 23-constructor sum whose largest
//! constructor has ten positional fields, several of them one-byte
//! enumerations.  Reproducing that literally in Rust would make every
//! `NiceDeclaration` as large as its largest variant — around 200 bytes — and
//! would make the port unreadable, since `FunSig r p a i m rel tc cc x e` says
//! nothing about which `IsAbstract`-shaped thing is which.
//!
//! So each variant is `Variant(Range, Box<Payload>)` with a named-field payload
//! struct, exactly as `crate::concrete::Declaration` does.  That gives:
//!
//! * a 48-byte `NiceDeclaration` (range plus one pointer) instead of one sized
//!   by the fattest variant;
//! * one allocation per node rather than one per boxed field;
//! * field names that match the Haskell record selectors where there are any,
//!   and the Haskell comments where there are not.
//!
//! The variant names, their order and the order of the fields inside each
//! payload are upstream's, so the two trees still diff.
//!
//! Two further deviations:
//!
//! * `[NiceDeclaration]` becomes `Vec<NiceDeclaration>` rather than
//!   `Box<[NiceDeclaration]>` (which the concrete syntax uses): unlike the
//!   concrete tree, nice declarations are *rearranged* after they are built —
//!   `mkOldMutual` sorts them, `mkInterleavedMutual` regroups them — so the
//!   spare capacity earns its keep.
//! * `Eq` for [`DataRecOrFun`] ignores the pragmas, as upstream's hand-written
//!   instance does (`(==) = sameKind`).

use crate::common::pretty::{self, Doc};
use crate::common::Named_;
use crate::common::WithHiding;
use crate::common::{
    Access, Arg, ArgInfo, Catchall, CoverageCheck, Erased, ForceRecordEta, IsAbstract, IsInstance,
    IsMacro, KwRange, LensArgInfo, Origin, PositivityCheck, TerminationCheck as TerminationCheckOf,
    UniverseCheck,
};
use crate::concrete::name::{Name, QName};
use crate::concrete::{
    Declaration, DefParameters, Expr, ImportAs, ImportDirective, ModuleApplication, OpenShortHand,
    Parameters, Pattern, Pragma, RecordDirective, TacticAttribute, Telescope, WhereClause, LHS,
    RHS,
};
use crate::position::{fuse_ranges, HasRange, Range};
use agda_utils::List1;
use std::collections::BTreeMap;

/* -------------------------------------------------------------------------- */
/* Nice declarations                                                          */
/* -------------------------------------------------------------------------- */

/// The nice declarations.
///
/// No fixity declarations, and function definitions are contained in a single
/// constructor instead of spread out between type signatures and clauses.  The
/// `private`, `postulate`, `abstract` and `instance` modifiers have been
/// distributed to the individual declarations.
///
/// Observe the order of the payload fields:
///
/// ```text
/// Range
/// Fixity'
/// Access
/// IsAbstract
/// IsInstance
/// TerminationCheck
/// PositivityCheck
///
/// further attributes
///
/// (Q)Name
///
/// content (Expr, Declaration ...)
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NiceDeclaration {
    Axiom(Range, Box<Axiom>),
    NiceField(Range, Box<NiceField>),
    PrimitiveFunction(Range, Box<PrimitiveFunction>),
    NiceMutual(KwRange, Box<NiceMutual>),
    NiceModule(Range, Box<NiceModule>),
    NiceModuleMacro(Range, Box<NiceModuleMacro>),
    NiceOpen(KwRange, Box<NiceOpen>),
    NiceImport(Box<NiceImport>),
    NicePragma(Range, Box<Pragma>),
    NiceRecSig(Range, Box<NiceRecSig>),
    NiceDataSig(Range, Box<NiceDataSig>),
    /// An uncategorized function clause: could be a function clause without a
    /// type signature, or a pattern lhs (e.g. for an irrefutable `let`).  The
    /// [`Declaration`] is the actual `FunClause`.
    NiceFunClause(Range, Box<NiceFunClause>),
    FunSig(Range, Box<FunSig>),
    /// Block of function clauses (we have seen the type signature before).
    FunDef(Range, Box<FunDef>),
    NiceDataDef(Range, Box<NiceDataDef>),
    NiceLoneConstructor(KwRange, Vec<NiceConstructor>),
    NiceRecDef(Range, Box<NiceRecDef>),
    NicePatternSyn(Range, Box<NicePatternSyn>),
    NiceGeneralize(Range, Box<NiceGeneralize>),
    NiceUnquoteDecl(Range, Box<NiceUnquoteDecl>),
    NiceUnquoteDef(Range, Box<NiceUnquoteDef>),
    NiceUnquoteData(Range, Box<NiceUnquoteData>),
    NiceOpaque(KwRange, Box<NiceOpaque>),
}

/// Payload of [`NiceDeclaration::Axiom`].
///
/// `is_abstract` records whether the declaration was made in an `abstract`
/// block.  `info`: axioms and functions can be declared irrelevant; its
/// `Hiding` should be `NotHidden`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Axiom {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub instance: IsInstance,
    pub info: ArgInfo,
    pub name: Name,
    pub ty: Expr,
}

/// Payload of [`NiceDeclaration::NiceField`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceField {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub instance: IsInstance,
    pub tactic: TacticAttribute,
    pub name: Name,
    pub ty: Arg<Expr>,
}

/// Payload of [`NiceDeclaration::PrimitiveFunction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrimitiveFunction {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub name: Name,
    pub ty: Arg<Expr>,
}

/// Payload of [`NiceDeclaration::NiceMutual`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceMutual {
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub pos_check: PositivityCheck,
    pub decls: List1<NiceDeclaration>,
}

/// Payload of [`NiceDeclaration::NiceModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceModule {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub erased: Erased,
    pub name: QName,
    pub telescope: Telescope,
    pub decls: Vec<Declaration>,
}

/// Payload of [`NiceDeclaration::NiceModuleMacro`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceModuleMacro {
    pub access: Access,
    pub erased: Erased,
    pub name: Name,
    pub application: ModuleApplication,
    pub open: OpenShortHand,
    pub directive: ImportDirective,
}

/// Payload of [`NiceDeclaration::NiceOpen`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceOpen {
    pub name: QName,
    pub directive: ImportDirective,
}

/// Payload of [`NiceDeclaration::NiceImport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceImport {
    pub open: OpenShortHand,
    pub kw: KwRange,
    pub name: QName,
    pub as_or_args: ImportAs,
    pub directive: ImportDirective,
}

/// Payload of [`NiceDeclaration::NiceRecSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceRecSig {
    pub erased: Erased,
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub pos_check: PositivityCheck,
    pub uni_check: UniverseCheck,
    pub force_eta: ForceRecordEta,
    pub name: Name,
    pub params: Parameters,
    pub ty: Expr,
}

/// Payload of [`NiceDeclaration::NiceDataSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceDataSig {
    pub erased: Erased,
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub pos_check: PositivityCheck,
    pub uni_check: UniverseCheck,
    pub name: Name,
    pub params: Parameters,
    pub ty: Expr,
}

/// Payload of [`NiceDeclaration::NiceFunClause`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceFunClause {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub catchall: Catchall,
    pub decl: Declaration,
}

/// Payload of [`NiceDeclaration::FunSig`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunSig {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub instance: IsInstance,
    pub macro_: IsMacro,
    pub info: ArgInfo,
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub name: Name,
    pub ty: Expr,
}

/// Payload of [`NiceDeclaration::FunDef`].
///
/// `decls` are the original declarations that were processed into this
/// `FunDef`; they are only used in `not_so_nice_declarations`.
///
/// Andreas, 2017-01-01: because of issue #2372 we keep an `IsInstance` here —
/// an alias should know that it is an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunDef {
    pub decls: List1<Declaration>,
    pub is_abstract: IsAbstract,
    pub instance: IsInstance,
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub name: Name,
    pub clauses: List1<Clause>,
}

/// Payload of [`NiceDeclaration::NiceDataDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceDataDef {
    pub origin: Origin,
    pub is_abstract: IsAbstract,
    pub pos_check: PositivityCheck,
    pub uni_check: UniverseCheck,
    pub name: Name,
    pub params: DefParameters,
    pub constructors: Vec<NiceConstructor>,
}

/// Payload of [`NiceDeclaration::NiceRecDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceRecDef {
    pub origin: Origin,
    pub is_abstract: IsAbstract,
    pub pos_check: PositivityCheck,
    pub uni_check: UniverseCheck,
    pub force_eta: ForceRecordEta,
    pub name: Name,
    pub directives: Vec<RecordDirective>,
    pub params: DefParameters,
    pub decls: Vec<Declaration>,
}

/// Payload of [`NiceDeclaration::NicePatternSyn`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NicePatternSyn {
    pub access: Access,
    pub name: Name,
    pub args: Vec<WithHiding<Name>>,
    pub pattern: Pattern,
}

/// Payload of [`NiceDeclaration::NiceGeneralize`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceGeneralize {
    pub access: Access,
    pub info: ArgInfo,
    pub tactic: TacticAttribute,
    pub name: Name,
    pub ty: Expr,
}

/// Payload of [`NiceDeclaration::NiceUnquoteDecl`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceUnquoteDecl {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub instance: IsInstance,
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub names: Vec<Name>,
    pub expr: Expr,
}

/// Payload of [`NiceDeclaration::NiceUnquoteDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceUnquoteDef {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub term_check: TerminationCheck,
    pub cov_check: CoverageCheck,
    pub names: Vec<Name>,
    pub expr: Expr,
}

/// Payload of [`NiceDeclaration::NiceUnquoteData`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceUnquoteData {
    pub access: Access,
    pub is_abstract: IsAbstract,
    pub pos_check: PositivityCheck,
    pub uni_check: UniverseCheck,
    pub name: Name,
    pub constructors: Vec<Name>,
    pub expr: Expr,
}

/// Payload of [`NiceDeclaration::NiceOpaque`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NiceOpaque {
    pub unfolding: Vec<QName>,
    pub decls: Vec<NiceDeclaration>,
}

/// The termination check of a nice declaration: `Common.TerminationCheck`
/// specialised to the nicifier's notion of measure.
pub type TerminationCheck = TerminationCheckOf<Measure>;

/// A termination measure is, for now, a variable name.
pub type Measure = Name;

/// Only `Axiom`s.
pub type NiceConstructor = NiceTypeSignature;

/// Only `Axiom`s.
pub type NiceTypeSignature = NiceDeclaration;

/// One clause in a function definition.
///
/// There is no guarantee that the [`LHS`] actually declares the [`Name`]; that
/// has to be checked later.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub name: Name,
    pub catchall: Catchall,
    pub info: ArgInfo,
    pub lhs: LHS,
    pub rhs: RHS,
    pub where_clause: WhereClause,
    pub with_clauses: Vec<Clause>,
}

impl LensArgInfo for Clause {
    fn get_arg_info(&self) -> ArgInfo {
        self.info.clone()
    }

    fn map_arg_info(&mut self, f: impl FnOnce(ArgInfo) -> ArgInfo) {
        let ai = std::mem::take(&mut self.info);
        self.info = f(ai);
    }
}

/* -------------------------------------------------------------------------- */
/* Mutual checks                                                              */
/* -------------------------------------------------------------------------- */

/// When processing a mutual block we collect the various checks present in the
/// block before combining them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MutualChecks {
    pub termination: Vec<TerminationCheck>,
    pub coverage: Vec<CoverageCheck>,
    pub positivity: Vec<PositivityCheck>,
}

impl MutualChecks {
    /// `mempty`.
    pub fn new() -> MutualChecks {
        MutualChecks::default()
    }

    /// The `Semigroup` instance, in place: `self <> other`.
    pub fn append(&mut self, other: MutualChecks) {
        self.termination.extend(other.termination);
        self.coverage.extend(other.coverage);
        self.positivity.extend(other.positivity);
    }

    /// The `Semigroup` instance: `self <> other`.
    pub fn appended(mut self, other: MutualChecks) -> MutualChecks {
        self.append(other);
        self
    }
}

/// In an inferred `mutual` block we keep accumulating nice declarations until
/// all of the lone signatures have an attached definition.  The type is
/// therefore a bit span-like: we return an initial segment (the inferred mutual
/// block) together with leftovers.
#[derive(Clone, Debug)]
pub struct InferredMutual {
    /// Checks for this block.
    pub checks: MutualChecks,
    /// The mutual block.
    pub block: Vec<NiceDeclaration>,
    /// The leftovers.
    pub leftovers: Vec<NiceDeclaration>,
}

impl InferredMutual {
    /// `extendInferredBlock`: push `d` onto the front of the block.
    pub fn extend(mut self, d: NiceDeclaration) -> InferredMutual {
        self.block.insert(0, d);
        self
    }
}

/* -------------------------------------------------------------------------- */
/* Interleaved mutual blocks                                                  */
/* -------------------------------------------------------------------------- */

/// In an `interleaved mutual` block we collect the data signatures, function
/// signatures, and their associated constructors and function clauses.
///
/// Each signature is given a position in the block (from 0 onwards) and each set
/// of constructors / clauses is given a *distinct* one.  This allows for
/// interleaved forward declarations similar to what one gets in a new-style
/// mutual block.
pub type InterleavedMutual = BTreeMap<Name, InterleavedDecl>;

/// A signature in an `interleaved mutual` block, with whatever has been
/// attached to it so far.
#[derive(Clone, Debug)]
pub enum InterleavedDecl {
    InterleavedData {
        /// Internal number of the data signature.
        num: DeclNum,
        /// The data signature.
        sig: NiceDeclaration,
        /// Constructors associated to the data signature.
        data_cons: Option<(DeclNum, List1<(DefParameters, Vec<NiceConstructor>)>)>,
    },
    InterleavedFun {
        /// Internal number of the function signature.
        num: DeclNum,
        /// The function signature.
        sig: NiceDeclaration,
        /// Function clauses associated to the function signature.
        fun_clauses: Option<(DeclNum, List1<(List1<Declaration>, List1<Clause>)>)>,
    },
}

impl InterleavedDecl {
    /// `interleavedDeclNum`.
    pub fn num(&self) -> DeclNum {
        match self {
            InterleavedDecl::InterleavedData { num, .. }
            | InterleavedDecl::InterleavedFun { num, .. } => *num,
        }
    }

    /// `interleavedDeclSig`.
    pub fn sig(&self) -> &NiceDeclaration {
        match self {
            InterleavedDecl::InterleavedData { sig, .. }
            | InterleavedDecl::InterleavedFun { sig, .. } => sig,
        }
    }

    /// `isInterleavedFun`.
    pub fn is_interleaved_fun(&self) -> bool {
        matches!(self, InterleavedDecl::InterleavedFun { .. })
    }

    /// `isInterleavedData`.
    pub fn is_interleaved_data(&self) -> bool {
        matches!(self, InterleavedDecl::InterleavedData { .. })
    }
}

impl HasRange for InterleavedDecl {
    fn range(&self) -> Range {
        self.sig().range()
    }
}

/// Extra state for the `Nice` monad to process interleaved mutual blocks.
///
/// Upstream `ISt`.
#[derive(Clone, Debug, Default)]
pub struct InterleavedState {
    pub mutual: InterleavedMutual,
    pub checks: MutualChecks,
    pub current_decl_num: DeclNum,
}

/// Numbering declarations in an `interleaved mutual` block.
///
/// Deviation: upstream uses `Int`; these count declarations in a single block,
/// so 32 bits is ample (see the `Nat` note in `crate::common`).
pub type DeclNum = u32;

/* -------------------------------------------------------------------------- */
/* Kinds of block                                                             */
/* -------------------------------------------------------------------------- */

/// Several declarations expect only type signatures as sub-declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum KindOfBlock {
    /// `postulate`.
    PostulateBlock,
    /// `primitive`.
    PrimitiveBlock,
    /// `field`.  Ensured by the parser.
    FieldBlock,
    /// `data ... where`.  Here we got a bad error message for Agda 2.5
    /// (issue #1698).
    DataBlock,
    /// `constructor`, in `interleaved mutual`.
    ConstructorBlock,
}

/* -------------------------------------------------------------------------- */
/* Ranges                                                                     */
/* -------------------------------------------------------------------------- */

impl HasRange for NiceDeclaration {
    fn range(&self) -> Range {
        use NiceDeclaration::*;
        match self {
            Axiom(r, _)
            | NiceField(r, _)
            | NiceModule(r, _)
            | NiceModuleMacro(r, _)
            | NicePragma(r, _)
            | PrimitiveFunction(r, _)
            | FunSig(r, _)
            | FunDef(r, _)
            | NiceDataDef(r, _)
            | NiceRecDef(r, _)
            | NiceRecSig(r, _)
            | NiceDataSig(r, _)
            | NicePatternSyn(r, _)
            | NiceGeneralize(r, _)
            | NiceFunClause(r, _)
            | NiceUnquoteDecl(r, _)
            | NiceUnquoteDef(r, _)
            | NiceUnquoteData(r, _) => r.clone(),
            NiceMutual(kwr, b) => kwr.range().fuse(&range_of_slice(b.decls.as_slice())),
            NiceLoneConstructor(kwr, ds) => kwr.range().fuse(&range_of_slice(ds)),
            NiceOpen(kwr, b) => fuse_ranges([kwr.range(), b.name.range(), b.directive.range()]),
            NiceImport(b) => fuse_ranges([
                b.open.range(),
                b.kw.range(),
                b.name.range(),
                b.as_or_args.range(),
                b.directive.range(),
            ]),
            NiceOpaque(kwr, b) => fuse_ranges([
                kwr.range(),
                range_of_slice(&b.unfolding),
                range_of_slice(&b.decls),
            ]),
        }
    }
}

fn range_of_slice<T: HasRange>(xs: &[T]) -> Range {
    fuse_ranges(xs.iter().map(HasRange::range))
}

/* -------------------------------------------------------------------------- */
/* Pretty printing                                                            */
/* -------------------------------------------------------------------------- */

impl NiceDeclaration {
    /// The `Pretty` instance.
    pub fn pretty(&self) -> Doc {
        use NiceDeclaration::*;
        fn t(s: &str) -> Doc {
            pretty::text(s)
        }
        match self {
            Axiom(_, b) => t("postulate")
                .beside_sp(name_doc(&b.name))
                .beside_sp(t(":"))
                .beside_sp(t("_")),
            NiceField(_, b) => t("field").beside_sp(name_doc(&b.name)),
            PrimitiveFunction(_, b) => t("primitive").beside_sp(name_doc(&b.name)),
            NiceMutual(..) => t("mutual"),
            NiceOpaque(_, b) => t("opaque").beside_sp(pretty::nest(
                2,
                pretty::vcat(b.decls.iter().map(NiceDeclaration::pretty)),
            )),
            NiceModule(_, b) => t("module")
                .beside_sp(t(&b.name.to_string()))
                .beside_sp(t("where")),
            NiceModuleMacro(_, b) => t("module")
                .beside_sp(name_doc(&b.name))
                .beside_sp(t("= ...")),
            NiceOpen(_, b) => t("open").beside_sp(t(&b.name.to_string())),
            NiceImport(b) => t("import").beside_sp(t(&b.name.to_string())),
            NicePragma(..) => t("{-# ... #-}"),
            NiceRecSig(_, b) => t("record").beside_sp(name_doc(&b.name)),
            NiceDataSig(_, b) => t("data").beside_sp(name_doc(&b.name)),
            NiceFunClause(..) => t("<function clause>"),
            FunSig(_, b) => name_doc(&b.name).beside_sp(t(":")).beside_sp(t("_")),
            FunDef(_, b) => name_doc(&b.name).beside_sp(t("= _")),
            NiceDataDef(_, b) => t("data").beside_sp(name_doc(&b.name)).beside_sp(t("where")),
            NiceLoneConstructor(..) => t("data _ where"),
            NiceRecDef(_, b) => t("record")
                .beside_sp(name_doc(&b.name))
                .beside_sp(t("where")),
            NicePatternSyn(_, b) => t("pattern").beside_sp(name_doc(&b.name)),
            NiceGeneralize(_, b) => t("variable").beside_sp(name_doc(&b.name)),
            NiceUnquoteDecl(..) => t("<unquote declarations>"),
            NiceUnquoteDef(..) => t("<unquote definitions>"),
            NiceUnquoteData(..) => t("<unquote data types>"),
        }
    }
}

fn name_doc(x: &Name) -> Doc {
    pretty::text(x.to_string())
}

impl std::fmt::Display for NiceDeclaration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", pretty::render(&self.pretty()))
    }
}

/// `declName`: how the kind of declaration is named in error messages.
///
/// Note the plural: the messages that use this read "... are not allowed in
/// macro blocks".
pub fn decl_name(d: &NiceDeclaration) -> &'static str {
    use NiceDeclaration::*;
    match d {
        Axiom(..) => "Postulates",
        NiceField(..) => "Fields",
        NiceMutual(..) => "Mutual blocks",
        NiceModule(..) => "Modules",
        NiceModuleMacro(..) => "Modules",
        NiceOpen(..) => "Open declarations",
        NiceImport(..) => "Import statements",
        NicePragma(..) => "Pragmas",
        PrimitiveFunction(..) => "Primitive declarations",
        NicePatternSyn(..) => "Pattern synonyms",
        NiceGeneralize(..) => "Generalized variables",
        NiceUnquoteDecl(..) => "Unquoted declarations",
        NiceUnquoteDef(..) => "Unquoted definitions",
        NiceUnquoteData(..) => "Unquoted data types",
        NiceRecSig(..) => "Records",
        NiceDataSig(..) => "Data types",
        NiceFunClause(..) => "Functions without a type signature",
        FunSig(..) => "Type signatures",
        FunDef(..) => "Function definitions",
        NiceRecDef(..) => "Records",
        NiceDataDef(..) => "Data types",
        NiceLoneConstructor(..) => "Constructors",
        NiceOpaque(..) => "Opaque blocks",
    }
}

/* -------------------------------------------------------------------------- */
/* The kind of a forward declaration                                          */
/* -------------------------------------------------------------------------- */

/// Are we nicifying a mutual block?
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InMutual {
    /// We are nicifying a mutual block.
    InMutual,
    /// We are nicifying declarations not in a mutual block.
    NotInMutual,
}

/// The kind of a forward declaration.
#[derive(Clone, Debug)]
pub enum DataRecOrFun {
    /// Name of a data type.
    DataName {
        pos_check: PositivityCheck,
        uni_check: UniverseCheck,
    },
    /// Name of a record type.
    RecName {
        pos_check: PositivityCheck,
        uni_check: UniverseCheck,
        force_eta: ForceRecordEta,
    },
    /// Name of a function.
    FunName(ArgInfo, TerminationCheck, CoverageCheck),
}

/// Pragmas are ignored when checking equality, exactly as upstream's
/// hand-written instance (`(==) = sameKind`) does.
impl PartialEq for DataRecOrFun {
    fn eq(&self, other: &Self) -> bool {
        self.same_kind(other)
    }
}

impl Eq for DataRecOrFun {}

impl DataRecOrFun {
    /// `sameKind`.
    pub fn same_kind(&self, other: &DataRecOrFun) -> bool {
        use DataRecOrFun::*;
        matches!(
            (self, other),
            (DataName { .. }, DataName { .. })
                | (RecName { .. }, RecName { .. })
                | (FunName(..), FunName(..))
        )
    }

    /// `mergeDataRecOrFun`: monoidal for `DataName` and `RecName`; returns the
    /// first `FunName`, discarding the second.
    pub fn merge(self, other: DataRecOrFun) -> Option<DataRecOrFun> {
        use DataRecOrFun::*;
        match (self, other) {
            (
                DataName {
                    pos_check: pc,
                    uni_check: uc,
                },
                DataName {
                    pos_check: pc2,
                    uni_check: uc2,
                },
            ) => Some(DataName {
                pos_check: pc.append(pc2),
                uni_check: uc.append(uc2),
            }),
            (
                RecName {
                    pos_check: pc,
                    uni_check: uc,
                    force_eta: eta,
                },
                RecName {
                    pos_check: pc2,
                    uni_check: uc2,
                    force_eta: eta2,
                },
            ) => Some(RecName {
                pos_check: pc.append(pc2),
                uni_check: uc.append(uc2),
                force_eta: eta.append(eta2),
            }),
            (f @ FunName(..), FunName(..)) => Some(f),
            _ => None,
        }
    }

    /// The `Pretty` instance, as a plain string: it is always one of three
    /// fixed words, and every use site splices it into a larger sentence.
    pub fn pretty_string(&self) -> &'static str {
        match self {
            DataRecOrFun::DataName { .. } => "data type",
            DataRecOrFun::RecName { .. } => "record type",
            DataRecOrFun::FunName(..) => "function",
        }
    }

    /// `isFunName`.
    pub fn is_fun_name(&self) -> bool {
        matches!(self, DataRecOrFun::FunName(..))
    }

    /// `terminationCheck`.
    pub fn termination_check(&self) -> TerminationCheck {
        match self {
            DataRecOrFun::FunName(_, tc, _) => tc.clone(),
            _ => TerminationCheck::TerminationCheck,
        }
    }

    /// `coverageCheck`.
    pub fn coverage_check(&self) -> CoverageCheck {
        match self {
            DataRecOrFun::FunName(_, _, cc) => *cc,
            _ => CoverageCheck::YesCoverageCheck,
        }
    }

    /// `positivityCheck`.
    pub fn positivity_check(&self) -> PositivityCheck {
        match self {
            DataRecOrFun::DataName { pos_check, .. } | DataRecOrFun::RecName { pos_check, .. } => {
                *pos_check
            }
            DataRecOrFun::FunName(..) => PositivityCheck::YesPositivityCheck,
        }
    }

    /// `universeCheck`.
    pub fn universe_check(&self) -> UniverseCheck {
        match self {
            DataRecOrFun::DataName { uni_check, .. } | DataRecOrFun::RecName { uni_check, .. } => {
                *uni_check
            }
            DataRecOrFun::FunName(..) => UniverseCheck::YesUniverseCheck,
        }
    }

    /// `forceRecordEta`.
    pub fn force_record_eta(&self) -> ForceRecordEta {
        match self {
            DataRecOrFun::RecName { force_eta, .. } => *force_eta,
            _ => ForceRecordEta::NoForceRecordEta,
        }
    }

    /// `mutualChecks`.
    pub fn mutual_checks(&self) -> MutualChecks {
        MutualChecks {
            termination: vec![self.termination_check()],
            coverage: vec![self.coverage_check()],
            positivity: vec![self.positivity_check()],
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Field accessors used by the block modifiers                                */
/* -------------------------------------------------------------------------- */
//
// `mkPrivate`, `mkAbstract`, `mkInstance` and `mkMacro` upstream are giant
// case-expressions that rebuild a constructor with one field replaced.  Here
// they can mutate in place, which needs these accessors.

impl NiceDeclaration {
    /// The `Access` field, for the declarations that have one.
    pub fn access_mut(&mut self) -> Option<&mut Access> {
        use NiceDeclaration::*;
        Some(match self {
            Axiom(_, b) => &mut b.access,
            NiceField(_, b) => &mut b.access,
            PrimitiveFunction(_, b) => &mut b.access,
            NiceModule(_, b) => &mut b.access,
            NiceModuleMacro(_, b) => &mut b.access,
            FunSig(_, b) => &mut b.access,
            NiceRecSig(_, b) => &mut b.access,
            NiceDataSig(_, b) => &mut b.access,
            NiceFunClause(_, b) => &mut b.access,
            NiceUnquoteDecl(_, b) => &mut b.access,
            NiceUnquoteDef(_, b) => &mut b.access,
            NicePatternSyn(_, b) => &mut b.access,
            NiceGeneralize(_, b) => &mut b.access,
            _ => return None,
        })
    }

    /// The `IsAbstract` field, for the declarations that have one.
    pub fn is_abstract_mut(&mut self) -> Option<&mut IsAbstract> {
        use NiceDeclaration::*;
        Some(match self {
            Axiom(_, b) => &mut b.is_abstract,
            NiceField(_, b) => &mut b.is_abstract,
            PrimitiveFunction(_, b) => &mut b.is_abstract,
            NiceModule(_, b) => &mut b.is_abstract,
            FunSig(_, b) => &mut b.is_abstract,
            FunDef(_, b) => &mut b.is_abstract,
            NiceRecSig(_, b) => &mut b.is_abstract,
            NiceDataSig(_, b) => &mut b.is_abstract,
            NiceFunClause(_, b) => &mut b.is_abstract,
            NiceDataDef(_, b) => &mut b.is_abstract,
            NiceRecDef(_, b) => &mut b.is_abstract,
            NiceUnquoteDecl(_, b) => &mut b.is_abstract,
            NiceUnquoteDef(_, b) => &mut b.is_abstract,
            NiceUnquoteData(_, b) => &mut b.is_abstract,
            _ => return None,
        })
    }

    /// The `IsInstance` field, for the declarations that have one.
    pub fn is_instance_mut(&mut self) -> Option<&mut IsInstance> {
        use NiceDeclaration::*;
        Some(match self {
            Axiom(_, b) => &mut b.instance,
            FunSig(_, b) => &mut b.instance,
            FunDef(_, b) => &mut b.instance,
            NiceUnquoteDecl(_, b) => &mut b.instance,
            _ => return None,
        })
    }

    /// `niceHasAbstract`: has the declaration a field of type `IsAbstract`?
    ///
    /// Note that this is *not* `is_abstract_mut().is_some()`: upstream
    /// deliberately reports `Nothing` for `Axiom`, `FunSig`, `NiceRecSig` and
    /// `NiceDataSig`, which do have the field but are not definitions.
    pub fn nice_has_abstract(&self) -> Option<IsAbstract> {
        use NiceDeclaration::*;
        Some(match self {
            Axiom(..) => return None,
            NiceField(_, b) => b.is_abstract,
            PrimitiveFunction(_, b) => b.is_abstract,
            NiceMutual(..) => return None,
            NiceLoneConstructor(..) => return None,
            NiceModule(_, b) => b.is_abstract,
            NiceModuleMacro(..) => return None,
            NiceOpen(..) => return None,
            NiceImport(..) => return None,
            NicePragma(..) => return None,
            NiceRecSig(..) => return None,
            NiceDataSig(..) => return None,
            NiceFunClause(_, b) => b.is_abstract,
            FunSig(..) => return None,
            FunDef(_, b) => b.is_abstract,
            NiceDataDef(_, b) => b.is_abstract,
            NiceRecDef(_, b) => b.is_abstract,
            NicePatternSyn(..) => return None,
            NiceGeneralize(..) => return None,
            NiceUnquoteDecl(_, b) => b.is_abstract,
            NiceUnquoteDef(_, b) => b.is_abstract,
            NiceUnquoteData(_, b) => b.is_abstract,
            NiceOpaque(..) => return None,
        })
    }
}

/// `WithHiding (Named_ Name)`, the element type of [`DefParameters`].
pub type DefParameter = WithHiding<Named_<Name>>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::{CoverageCheck, PositivityCheck, UniverseCheck};

    fn data_name() -> DataRecOrFun {
        DataRecOrFun::DataName {
            pos_check: PositivityCheck::YesPositivityCheck,
            uni_check: UniverseCheck::YesUniverseCheck,
        }
    }

    fn rec_name() -> DataRecOrFun {
        DataRecOrFun::RecName {
            pos_check: PositivityCheck::YesPositivityCheck,
            uni_check: UniverseCheck::YesUniverseCheck,
            force_eta: ForceRecordEta::NoForceRecordEta,
        }
    }

    fn fun_name() -> DataRecOrFun {
        DataRecOrFun::FunName(
            crate::common::default_arg_info(),
            TerminationCheck::TerminationCheck,
            CoverageCheck::YesCoverageCheck,
        )
    }

    #[test]
    fn equality_of_kinds_ignores_the_pragmas() {
        let no_pos = DataRecOrFun::DataName {
            pos_check: PositivityCheck::NoPositivityCheck,
            uni_check: UniverseCheck::NoUniverseCheck,
        };
        assert_eq!(data_name(), no_pos);
        assert_ne!(data_name(), rec_name());
        assert_ne!(rec_name(), fun_name());
        assert_ne!(data_name(), fun_name());
    }

    #[test]
    fn merging_kinds_conjoins_the_pragmas() {
        let a = DataRecOrFun::DataName {
            pos_check: PositivityCheck::NoPositivityCheck,
            uni_check: UniverseCheck::YesUniverseCheck,
        };
        let merged = a.merge(data_name()).unwrap();
        assert_eq!(
            merged.positivity_check(),
            PositivityCheck::NoPositivityCheck
        );
        assert_eq!(merged.universe_check(), UniverseCheck::YesUniverseCheck);
        assert!(data_name().merge(rec_name()).is_none());
    }

    #[test]
    fn defaults_of_the_kind_projections() {
        assert_eq!(
            data_name().coverage_check(),
            CoverageCheck::YesCoverageCheck
        );
        assert_eq!(
            fun_name().positivity_check(),
            PositivityCheck::YesPositivityCheck
        );
        assert_eq!(fun_name().universe_check(), UniverseCheck::YesUniverseCheck);
        assert_eq!(
            fun_name().force_record_eta(),
            ForceRecordEta::NoForceRecordEta
        );
        assert!(fun_name().is_fun_name());
        assert!(!data_name().is_fun_name());
    }

    #[test]
    fn kinds_print_as_upstream() {
        assert_eq!(data_name().pretty_string(), "data type");
        assert_eq!(rec_name().pretty_string(), "record type");
        assert_eq!(fun_name().pretty_string(), "function");
    }

    #[test]
    fn mutual_checks_concatenate() {
        let mut a = fun_name().mutual_checks();
        a.append(data_name().mutual_checks());
        assert_eq!(a.termination.len(), 2);
        assert_eq!(a.coverage.len(), 2);
        assert_eq!(a.positivity.len(), 2);
    }
}
