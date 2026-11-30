//! Mirrors `Agda.Syntax.Common`, together with `Agda.Syntax.Common.Aspect` and
//! `Agda.Syntax.Common.KeywordRange`.
//!
//! The Haskell module is one 4000-line file that re-exports
//! `Agda.Syntax.Common.KeywordRange`, `Agda.Syntax.TopLevelModuleName.Boot` and
//! `Induction`.  Here it is split into private submodules by topic, and every
//! name is re-exported from this module, so the public surface stays flat:
//! `agda_syntax::common::Hiding` resolves, whichever file `Hiding` happens to
//! live in.
//!
//! | submodule            | section of `Common.hs`                                     |
//! |----------------------|------------------------------------------------------------|
//! | `support`            | the `Agda.Utils.*` classes the module is stated in terms of |
//! | `basics`             | `Nat`, `IsMain`, `FileType`, `Language`, the small enums, the check flags |
//! | `aspect`             | `Agda.Syntax.Common.Aspect`                                |
//! | `keyword_range`      | `Agda.Syntax.Common.KeywordRange`                          |
//! | `pretty` (public)    | `Agda.Syntax.Common.Pretty`, imported but not re-exported  |
//! | `record`             | eta-equality, record directives, data-or-record            |
//! | `hiding`             | `Overlappable`, `OverlapMode`, `Hiding`, `WithHiding`      |
//! | `modality`           | `UnderAddition`, `UnderComposition`, `Modality`            |
//! | `quantity`           | `Quantity`, its origins, and `Erased`                      |
//! | `relevance`          | `Relevance` and its origins                                |
//! | `cohesion`           | `Cohesion`                                                 |
//! | `polarity`           | `ModalPolarity`, `PolarityModality`                        |
//! | `lock`               | `Annotation`, `Lock`, `RewriteAnn`                         |
//! | `origin`             | `Origin`, `WithOrigin`, `ConOrigin`, `ProjOrigin`          |
//! | `free_variables`     | `FreeVariables`                                            |
//! | `arg`                | `ArgInfo`, `Arg`                                           |
//! | `named`              | `Named`, `NamedArg`, `ArgName`                             |
//! | `ranged`             | `Ranged`, `RawName`                                        |
//! | `ids`                | `NameId`, `MetaId`, `ProblemId`, `OpaqueId`, `InteractionId` |
//! | `placeholder`        | `MaybePlaceholder`                                         |
//! | `declaration`        | `Access`, `IsAbstract`, `IsInstance`, `IsMacro`, `IsOpaque` |
//! | `fixity`             | `Fixity`, `Fixity'`                                        |
//! | `import_directive`   | `ImportDirective`, `Using`, `Renaming`                     |
//! | `rewrite`            | `RewriteEqn`                                               |
//! | `notation`           | `Notation`, `NotationPart`                                 |
//!
//! # Deviation from the Haskell original
//!
//! Beyond the per-item notes in the submodules, four conventions run through
//! the whole port:
//!
//! * **Lens classes become getter/mapper traits.**  `LensHiding`,
//!   `LensModality`, `LensNamed` and friends keep their names, but a van
//!   Laarhoven `Lens' a b` is expressed as `get_b(&self) -> B` plus
//!   `map_b(&mut self, impl FnOnce(B) -> B)`, with `set_b` defaulting to
//!   `map_b(|_| b)`.  The laws are unchanged: `get` after `set` is the value
//!   set, `set` after `get` is the identity, and `map` is `set . f . get`.
//!   Haskell's `default` class methods (which derive `LensHiding` from
//!   `LensArgInfo`, and so on) cannot be blanket impls in Rust — they would
//!   overlap with the base instances — so they appear as the free functions
//!   `get_hiding_arg_info`, `get_relevance_mod`, ... that the Haskell
//!   instances are themselves written in terms of.
//! * **`Semigroup`/`Monoid` become `append`/`Default`.**  Where the Haskell has
//!   `instance Semigroup T`, the Rust type has an inherent
//!   `fn append(self, other: Self) -> Self`; where it has `instance Monoid T`,
//!   the type also implements `Default` with `mempty` as the default value.
//!   Partial semigroups (`Hiding`, `Overlappable`) panic on the combinations
//!   upstream marks `__IMPOSSIBLE__`.
//! * **`Pretty` is [`pretty::Pretty`], with `Display` alongside it for the
//!   flat cases.**  Every Haskell `Pretty` instance is a `Pretty` impl here,
//!   and the combinators that take a `Doc` (`prettyHiding`, `prettyQuantity`,
//!   ...) take and return a [`pretty::Doc`].  The enumerations whose
//!   `pretty` is a fixed string additionally implement
//!   [`std::fmt::Display`] — that is where the string lives, and their
//!   `pretty` is `text_non_empty` of it — so that `format!("{h}")` works on a
//!   `Hiding` without building a document.  Structured printers
//!   (`Modality`, `Arg`, `Named`, `ImportDirective`, `RewriteEqn`, ...) have
//!   `Pretty` only.
//! * **Primed names lose the prime.**  `Foo' a` becomes `Foo<A>` as the porting
//!   rules prescribe, which means the unparametrised aliases that upstream
//!   calls `Foo` (`HasEta`, `DataOrRecord`) have no Rust counterpart: write
//!   `HasEta<PatternOrCopattern>` instead.  A primed name that is *not* a
//!   parametrised version of another type keeps the prime as a trailing
//!   underscore: `Fixity'` is [`Fixity_`], `morePolarity'` is
//!   [`more_polarity_`].
//!
//! `NFData` has no counterpart: Rust values are already in normal form, and
//! neither does the `Num`/`Integral`/`Enum` boilerplate on the identifier
//! newtypes: `succ`/`pred` are inherent methods and the numeric instances exist
//! upstream only so that a counter can be incremented.
//!
//! `NameId`, `MetaId` and `OpaqueId` count with a `u64` and `ProblemId` with a
//! `u64` as upstream does, but [`Nat`] — Haskell's `Int` — is 32 bits here;
//! see its documentation.

mod arg;
// `Agda.Syntax.Common.Aspect` is a module upstream, not just a section of
// `Common.hs`, so it stays reachable by path (`common::aspect::Induction`) as
// well as through the flat re-export below.
pub mod aspect;
mod basics;
mod cohesion;
mod declaration;
mod fixity;
mod free_variables;
mod hiding;
mod ids;
mod import_directive;
mod keyword_range;
mod lock;
mod modality;
mod named;
mod notation;
mod origin;
mod placeholder;
mod polarity;
mod quantity;
/// `Agda.Syntax.Common.Pretty`: the annotated `Doc` and the layout engine.
///
/// Unlike `Aspect` and `KeywordRange`, this module is *not* re-exported flat:
/// `Agda.Syntax.Common` imports it without re-exporting it, so its names stay
/// under `agda_syntax::common::pretty`.
pub mod pretty;
mod ranged;
mod record;
mod relevance;
mod rewrite;
mod support;

pub use arg::*;
pub use aspect::*;
pub use basics::*;
pub use cohesion::*;
pub use declaration::*;
pub use fixity::*;
pub use free_variables::*;
pub use hiding::*;
pub use ids::*;
pub use import_directive::*;
pub use keyword_range::*;
pub use lock::*;
pub use modality::*;
pub use named::*;
pub use notation::*;
pub use origin::*;
pub use placeholder::*;
pub use polarity::*;
pub use quantity::*;
pub use ranged::*;
pub use record::*;
pub use relevance::*;
pub use rewrite::*;
pub use support::*;

/// `Agda.Syntax.Common` re-exports `Agda.Syntax.TopLevelModuleName.Boot`.
pub use crate::top_level_module_name::boot::{
    ModuleNameHash, TopLevelModuleName, TopLevelModuleNameParts,
};
