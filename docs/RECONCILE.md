# Reconciliation log

Cross-module mismatches to fix once the parallel port lands. Each entry names
the two sides so the fix is mechanical.

## Open

| # | Item | Sides | Fix |
|---|------|-------|-----|
| 1 | `NameId` shape | `concrete/name.rs` assumes `pub struct NameId(pub u64, pub ModuleNameHash)`, constructed in exactly one private fn (`empty_name_id`). `Agda.Syntax.Common` owns the real definition. | One-line edit at the single construction site once `common` lands. |
| 2 | `Suffix` duplicated | `concrete/name.rs` defines `Suffix` locally because `Agda.Utils.Suffix` was not yet ported; the utils port defines `agda_utils::suffix`. | Delete the local copy, re-export from `agda_utils`. Upstream has it in `Agda.Utils.Suffix`, so utils is the correct home. |
| 3 | `pub mod` wiring | Agents that do not own a `mod.rs` report the lines it needs. | Coordinator adds them. Pending: `pub mod string_literals;` in `parser/mod.rs`. |
| 4 | `Ranged<T>` constructor | `literal.rs` and `parser/string_literals.rs` assume `crate::common::Ranged::new(range, value)`. | Confirm against the `common` port; two call sites if it differs. |
| 5 | `MetaId` | Assumed to live in `crate::common`. | Confirm with the `common` port. |
| 6 | `Boolean` / `IsBool` | `concrete/glyph.rs` imports them from `crate::common`; upstream has `Agda.Utils.Boolean`. | Decide the home — utils is likelier correct — then fix the one import. |
| 7 | `KillRange`/`Ord` for `TopLevelModuleName<Range>` | `literal.rs` assumes they exist. | Add to `top_level_module_name`. |
| 8 | `FileType` | `parser/literate.rs` assumes `crate::common::FileType` with variants `TexFileType`/`RstFileType`/`MdFileType`/`OrgFileType`/`TypstFileType`/`TreeFileType`. | Confirm against the `common` port. |
| 9a | `NameId` home **decided** | `NameId` is defined in `abstract_syntax::name` (16-byte `Copy` tuple struct). `concrete/name.rs` imports it from `crate::common` and constructs it positionally as `NameId(0, ModuleNameHash::NONE)`. | Add `pub use crate::abstract_syntax::name::NameId;` to `common/mod.rs` — a re-export, **not** a second definition, or `NoName`'s id field and `fresh_no_name` end up different types. Supersedes item 1. |
| 10 | **Fixity/notation types: DECIDED — `common` owns them** | Both `common/notation.rs` and `crate::notation` define `Notation`/`NotationPart`/`BoundVariablePosition`; similarly for the `Fixity` family. Checked against upstream: `Agda/Syntax/Common.hs` defines `PrecedenceLevel` (3585), `FixityLevel` (3587), `Associativity` (3610), `Fixity` (3621), `Fixity'` (3665), `Notation` (4170), `BoundVariablePosition` (4177), `NotationPart` (4196). `Fixity.hs` defines only `ThingWithFixity`, `ParenPreference`, `Precedence`, `PrecedenceStack`; `Notation.hs` only `HoleName`, `NotationKind`, `NewNotation`, `NotationSection`. The "import cycle" rationale does not hold — these are simply Common's types. | **`common` keeps the definitions** (PORTING.md rule 2, mirror the module tree). `fixity.rs` and `notation.rs` delete their copies and `pub use crate::common::{...}` instead, so their public API still reads as upstream's does for a module that imports `Agda.Syntax.Common`. Affects `fixity.rs` (940 lines) and `notation.rs` (1250 lines); mechanical but not small. |
| 11 | `Ranged<A>` exact shape | `notation.rs` assumes `Ranged { range, thing }` with `Ranged::new`, `Eq`/`Ord`/`Hash` on `thing` only. Also assumes `NamedArg<A>`, `named_arg`, `default_named_arg`, `set_named_arg`. | Confirm against `common`. |
| 12 | `RString` possible duplicate | `notation.rs` defines `pub type RString = Ranged<Symbol>`; `common` may too. | Keep one. |
| 13 | **`LitChar` must hold `u32`, not `char`** | `literal.rs` uses Rust `char` and rejects surrogates as `CharacterLiteralOutOfBounds`. But the oracle proves Agda *accepts* them: `test/Fail/Issue4999.agda` contains `'\xD800'`, which Haskell's `Char` holds and Rust's `char` cannot. Agda does not validate at lex time. | Change `LitChar` to `u32` and stop validating escapes in the lexer. Otherwise we reject a file upstream accepts, which is a real behavioural difference, not a representation detail. |
| 14 | **`QName` size conflict — needs a decision now** | The type-checker design requires `QName` to be **4 bytes** so that `Term` nodes stay 20 bytes (it even has `const _: () = assert!(size_of::<QName>() == 4)`). But `abstract_syntax::name::QName` is a `ModuleName` + `Name` struct, far larger. | Do **not** shrink the syntax `QName` — it needs its parts for scope checking and printing. Instead intern in the TC layer: `agda_tc::QNameId(u32)` indexing a table of `abstract_syntax::name::QName`. Both layers keep the representation they need, and the 4-byte assertion holds where it matters. |
| 15 | `List2<T>` and `Set1<T>` homes | `concrete/mod.rs` defines `List2<T>` locally (upstream: `Agda.Utils.List2`) and aliases `Set1<T> = List1<T>` (upstream: `Agda.Utils.Set1`). | Move both to `agda_utils` and re-export, matching upstream's module tree. |
| 16 | `Occurrence` home | `concrete/mod.rs` defines it, because upstream puts it in `Agda.TypeChecking.Positivity.Occurrence` — which would live in `agda-tc`, and `agda-tc` depends on `agda-syntax`, so that direction is a crate cycle. | Keep it in `concrete` (it is pure syntax: what a `POLARITY` pragma parses to) and have `agda_tc` re-export it. Documented deviation, not a defect. |
| 17 | `common/mod.rs` must re-export flat | Every consumer writes `use crate::common::{Arg, Named, ...}`, matching the single Haskell module. | `pub use arg::*;` etc. for every submodule. |
| 18 | `Token` is 120 bytes, should be ~64 | Measured by the lexer agent: `size_of::<Token>()` is set entirely by `RLiteral` (120), which is set entirely by `LitMeta` (88). Every other variant fits in 64. Over agda-stdlib + Cubical that is 328 MB of `Vec<Token>` instead of ~175 MB. | Box `LitMeta`'s payload in `crate::literal`. **In progress** — a reconciliation agent owns `literal.rs` and `string_literals.rs`. Call sites in `parser/lexer.rs` and `parser/tokens.rs` will need updating afterwards. |
| 19 | **Exit-code contract conflict — must be settled** | `ragda` exits **86** for an unimplemented stage (chosen disjoint from Agda's 0/1/42/71/113/120). The conformance harness expects **3**. Both are free; they simply have to agree. | Pick one and change the other. Also: `ragda` must implement the harness's `--conformance-capabilities` handshake (print `conformance-capabilities 1` and a `suites:` line), without which the harness refuses to credit *any* pass. |
| 20 | **`abstract_syntax::name::QName` is 320 bytes** | Measured. `ModuleName = Vec<Name>` (24) plus a `Name` that embeds *two* whole `concrete::name::Name`s by value. This makes `Literal` 320 bytes via `LitQName`, and `Token` 352 — which is why `tokens.rs::token_stays_small` (bound 128) now fails. It is also flatly incompatible with item 14, where the type-checker design wants a 4-byte `QName`. | Two independent moves: (a) box `LitQName`, which alone takes `Literal` from **320 to 32 bytes** — nothing outside `literal.rs` constructs or matches it, so it is cheap; (b) shrink `Name` itself, which embeds concrete names by value. Then re-decide the `Token` bound. This is now the largest single memory item in the front end. |
| 9 | `Boolean`/`IsBool` located | The `common` port has them in `common/support.rs` but not yet re-exported from `common/mod.rs`. | Re-export, or move to `agda_utils` per `Agda.Utils.Boolean`. Resolves item 6. |
| 21 | **Parser ↔ Concrete/Common helper API — open, 65 errors** | `parser/helpers.rs` and `parser/grammar.rs` were written against helper names that either do not exist (`attr_name`, `is_allowed_before_module`, `mk_bound_name`, `mk_bound_name_`, `mk_binder`, `set_arg_info`, `get_hiding`, `get_relevance`, `set_relevance`, `LensAttribute` unimported, `ExprWhere`/`WithHiding` used as tuple constructors) or landed in a different module than assumed (`is_pattern` is in `concrete/mod.rs`, not `concrete::pattern`). On top of that, 42 `E0659` ambiguities come from `grammar.rs`/`helpers.rs` globbing **both** `crate::common::*` and `crate::concrete::*` (and `parser::helpers::*`), which now collide on `expr_to_pattern`, `ImportDirective`, `Using`, `Renaming`, `ImportedName`, `RewriteEqn`. | Needs the same adjudication treatment as items 1/10 above: for each name, decide the home against the Haskell, then fix the importer. The glob collisions are mechanical once the homes are settled (add explicit imports). **Not yet adjudicated**; discovered while resolving items 1/4/5/10 — `concrete/mod.rs` grew `is_pattern`/`expr_to_pattern`/`expr_to_pattern_with_holes`/`span_allowed_before_module` after those items were listed. |

## Known failing tests

Reported by agents against files they do not own; fix during reconciliation.

| Test | Owner |
|------|-------|
| `notation::tests::the_documented_example` | Fixity+Notation |
| `parser::literate::tests::tex_marker_after_escaped_percent_does_start_a_code_block` | Glyph+Literate |
| `parser::tokens::tests::token_stays_small` | lexer subsystem |

## Fixed during reconciliation

* `notation.rs:403` — `set_named_arg(h, ...)` passed `&NamedArg<_>` where the
  function consumes a `NamedArg<_>`. Now `h.clone()`. Found by the Concrete AST
  agent; fixed by the coordinator.
* `position.rs` — four rendering divergences from Agda 2.9.0 (`line.col` not
  `line:col`, point intervals with no dash, abbreviated same-line end column,
  `Range` printing its spanning interval) and a spurious tab-stop rule in
  `move_by`. Found by the CLI agent; verified against the `Pretty` instances and
  live `agda` output; fixed by the coordinator.

## Resolved

| # | Item | Outcome |
|---|------|---------|
| 1 | `NameId` shape | **Superseded by the ruling below.** |
| 1/9a | `NameId` home — **`common` wins** | Upstream defines `data NameId = NameId !Word64 !ModuleNameHash` in `Agda/Syntax/Common.hs:3408`, so `common::ids::NameId` is canonical and the copy in `abstract_syntax/name.rs` is gone; that module now does `pub use crate::common::NameId;`, so every existing `abstract_syntax::name::NameId` path and the positional `NameId(0, ModuleNameHash::NONE)` in `concrete/name.rs` still compile. `new`, `EMPTY`, `id()` and `module()` moved to `common::ids`; the duplicate `next`/`prev`/`is_null` were dropped in favour of `common`'s `succ`/`pred`/`Null::null`. The hand-folded `Hash` went with the deleted copy: `common` derives it. |
| 10 | Fixity/notation types — **`common` owns them** | `crate::fixity` and `crate::notation` now `pub use crate::common::{...}` for `Fixity`, `Fixity'`, `FixityLevel`, `Associativity`, `PrecedenceLevel`, `Notation`, `NotationPart`, `BoundVariablePosition` and the `LensFixity`/`LensFixity'` classes; `ThingWithFixity`, `ParenPreference`, `Precedence`, `PrecedenceStack`, the bracket predicates, `HoleName`, `NotationKind`, `NewNotation`, `NotationSection`, `mk_notation`, `string_parts` and the inherent `holeTarget`/`isAHole`/`isBinder` methods stay where upstream has them. Where the two copies disagreed on *representation*, `common` adopted the richer one and its own tests were updated: `PrecedenceLevel` is the newtype over `f64`, not a bare alias, because `concrete::operators` keys a `BTreeMap` on it and `f64` is not `Ord`; `NotationPart`'s `HolePart`/`VarPart` keep the named fields and `usize` positions, because 90-odd call sites are written against them and `usize` is what indexes a hole list. Both modules' test suites pass unchanged. |
| 4/16-bis | `crate::internal` from `abstract_syntax` | `ProblemEq` is upstream's only use of `Agda.Syntax.Internal` inside `Agda.Syntax.Abstract`: its `problemInst :: Term` and `problemType :: Dom Type`. `Internal` lives in `agda-tc`, which depends on `agda-syntax`, so naming those types would be a crate cycle — and `ProblemEq` is reachable from the non-generic `RHS`/`Expr`, so a type parameter would infect the whole abstract syntax. Since `agda-tc` arena-allocates internal syntax and refers to it by 4-byte handles (`TermId`, `DomId`), what abstract syntax actually has to *store* is a handle, not a term. `abstract_syntax::{InternalTermId, InternalDomId}` are those handles — opaque here, representation-identical to `agda-tc`'s (`NonZeroU32` / `u32`), so the conversion is free — with identity `KillRange` impls, which is exact: arena `Term` nodes carry no ranges. Same shape of fix as item 16, in the other direction. |
| 5 | `HasRange`/`KillRange` for `()` | Added in `position.rs`, as upstream's trivial instances: range-polymorphic types are instantiated at `()` where range information is deliberately absent (`concrete/mod.rs:1513`). |
| 3-bis | `Null` for `ImportDirective`/`Using`, and `map_using` | `common/import_directive.rs` already had the `Null` impls, matching `Common.hs:3750` (null iff `UseEverything`, empty hiding, empty renaming, `public` ignored) and `:3792` (null iff `UseEverything`), and a free `map_using` matching `mapUsing` (which maps the whole *list* of imported names, not one name). The scope modules call them as methods, so both types gained inherent `is_null`, and `Using` an inherent `map_using`, delegating to what was already there. |

## Standing checks before declaring the front end done

* No type is defined in two places. `rg 'pub struct (Name|QName|Suffix|NameId)' crates/` should show one hit each.
* Every module reachable from `lib.rs` compiles, and `scripts/check.sh` reports
  zero errors.
* Sizes asserted in tests match the numbers written in the doc comments.
