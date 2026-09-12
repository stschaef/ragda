#![forbid(unsafe_code)]
//! Shared low-level utilities for the Rust Agda/Mikan implementation.
//!
//! Corresponds loosely to `Agda.Utils.*` in the Haskell sources, but leans on
//! the Rust standard library wherever the Haskell code was working around
//! laziness or the lack of mutable state.

pub mod bag;
pub mod bimap;
pub mod boolean;
pub mod cluster;
pub mod environment;
pub mod favorites;
pub mod file_name;
pub mod graph;
pub mod hash;
pub mod impossible;
pub mod interner;
pub mod list1;
pub mod memo;
pub mod null;
pub mod partial_ord;
pub mod permutation;
pub mod po_monoid;
pub mod range;
pub mod semi_ring;
pub mod singleton;
pub mod size;
pub mod suffix;
pub mod three;
pub mod time;
pub mod trie;
pub mod tuple;
pub mod update;
pub mod utf8;
pub mod var_set;
pub mod with_default;
pub mod zipper;

pub use bag::Bag;
pub use bimap::{BiMap, HasTag};
pub use boolean::{Boolean, IsBool};
pub use cluster::cluster;
pub use environment::{expand_env_var_telescope, expand_environment_variables, expand_vars};
pub use favorites::Favorites;
pub use file_name::AbsolutePath;
pub use interner::{Symbol, intern, resolve, with_resolved};
pub use list1::List1;
pub use memo::Memo;
pub use null::Null;
pub use partial_ord::{Comparable, PartialOrdering};
pub use permutation::{DoDrop, Drop, Permutation};
pub use po_monoid::{LeftClosedPOMonoid, POMonoid, POSemigroup};
pub use semi_ring::{SemiRing, StarSemiRing};
pub use singleton::Singleton;
pub use size::{HasSize, SizedThing};
pub use suffix::Suffix;
pub use three::{Either3, Three, map_either3, mk_either3, partition3, partition_eithers3};
pub use time::measure_time;
pub use trie::Trie;
pub use tuple::{first_result, fst3, map_pair_result, second_result, snd3, sort_pair, swap, thd3, uncurry3, uncurry4};
pub use update::{Dirty, eval_updater, sharing, update_option, update_vec};
pub use var_set::VarSet;
pub use with_default::WithDefault;
pub use zipper::{ListZipper, NextHole, Zipper};
// # `Agda.Utils.*` modules not ported here
//
// The Haskell `Agda.Utils.*` tree contains a long tail of modules that
// exist only to work around Haskell's laziness, its lack of mutable state,
// or a missing standard-library function, plus a handful that are simply
// out of scope for a general-purpose utility crate (GHC-FFI plumbing,
// GHC-primop bit-twiddling, a hand-rolled `getopt`). None of that survives
// the move to Rust unchanged; this list records, for every such module,
// what a caller should reach for instead (or, for the genuinely
// out-of-scope ones, where the functionality belongs instead), so that a
// reader diffing the two trees can see that nothing was silently dropped.
// Ported modules carry the same kind of note as a "# Deviation from the
// Haskell original" doc-comment section instead; this list is only for
// modules with *no* corresponding Rust file at all.
//
// ## Subsumed by `Option`/`Result`/iterators/closures
//
// `Agda.Utils.Maybe` (+ `Maybe/Strict.hs`, `Maybe/Unboxable.hs`) —
// `Option<T>` and its combinators (`map`, `and_then`, `unwrap_or`, ...).
// `Agda.Utils.Either` — `Result<A, E>` and its combinators.
// `Agda.Utils.Function` — plain function application/composition and
// `agda_utils::boolean`/`Ord` methods already cover `($$!)`, `applyWhen`,
// and friends. `Agda.Utils.Functor` — `Option`/`Iterator` combinators
// (`Decoration` specifically is already ported ahead of this crate landing,
// in `agda_syntax::common::support::Decoration` — see that module's
// doc comment). `Agda.Utils.Applicative` — generic `Applicative` helpers
// (`liftA4`, `foldA`, `forA`) have no polymorphic-effect target in Rust;
// callers write the concrete `Option`/`Result`/`Vec` version directly.
// `Agda.Utils.Monad` — likewise for `Monad`; `?`, `and_then`, and iterator
// adapters cover every call site. `Agda.Utils.Fail` — `Result<A, String>`.
// `Agda.Utils.ListT` — `Iterator` (Rust iterators are already lazy
// sequences; no monad-transformer wrapper is needed to get that).
// `Agda.Utils.Zip` — `Iterator::zip`. `Agda.Utils.Semigroup` (monad
// transformer `Semigroup` instances for `ExceptT`/`ReaderT`/`StateT`/
// `WriterT`/`MaybeT`) and `Agda.Utils.Monoid`'s transformer-adjacent pieces
// — no transformer stack exists in this port. `Agda.Utils.Monoid`'s
// `MaxNat`/`Fwd` — `std::cmp::max` / inline where used; not enough
// call sites to justify a shared newtype.
//
// ## Subsumed by Rust having no laziness to work around
//
// `Agda.Utils.StrictReader`, `StrictWriter`, `StrictState`, `StrictState2`,
// `StrictEndo`, `StrictFlipEndo`, `ExpandCase` — hand-rolled strict
// monad-transformer replacements, built because GHC's *default* monad
// transformers (and even `Control.Monad.State.Strict`) are not strict
// enough for hot loops. Rust has no default laziness to begin with: plain
// functions, closures and explicit state threading already have the
// strictness these modules exist to force. `Agda.Utils.ListInf` — infinite
// lazy streams; use `std::iter::successors`/a custom `Iterator` impl at
// each call site instead of a shared infinite-list wrapper (and see
// `agda_utils::size`'s deviation note for why `natSize`, the other half of
// this laziness trick, is not ported either).
//
// ## Subsumed by safe Rust already providing the primitive
//
// `Agda.Utils.Char` — `char` already guarantees a valid Unicode scalar
// value (excludes surrogates) at the type level; the module's entire
// purpose (mapping surrogates to U+FFFD) cannot arise. `Agda.Utils.Word` —
// `u32`/`u64` bit operations (`count_ones`, `trailing_zeros`, ...) are
// already safe, zero-cost stdlib methods; the Haskell module exists to wrap
// GHC `MagicHash` primops. `Agda.Utils.ByteArray` — same story for packed
// bit arrays; index into a `Vec<u64>`/use the `bitvec`-style pattern
// inline where needed. `Agda.Utils.Unsafe` (`unsafeComparePointers`) —
// cannot be ported at all: it is exactly one `unsafe` primop
// (`reallyUnsafePtrEquality#`), and this crate is `#![forbid(unsafe_code)]`;
// a caller wanting a pointer-identity fast path should use
// `Rc::ptr_eq`/`Arc::ptr_eq` (safe) on data already behind an `Rc`/`Arc`,
// or just compare by value. `Agda.Utils.IArray` — `Vec<T>`/`[T]`.
// `Agda.Utils.CompactRegion` — GHC RTS compact regions are a GC-specific
// feature with no Rust equivalent or need (Rust has no moving GC to pin
// data against). `Agda.Utils.Atomic` — `std::sync::Mutex`/`RwLock`, or
// `std::sync::atomic::*` for the genuinely lock-free case.
// `Agda.Utils.IORef` (+ `IORef/Strict.hs`) — `std::cell::{Cell, RefCell}`,
// or plain `&mut` where ownership allows it (Rust's ownership model makes
// most `IORef` usage unnecessary in the first place). `Agda.Utils.IO` (+
// `IO/Binary.hs`, `IO/Directory.hs`, `IO/TempFile.hs`, `IO/Terminal.hs`,
// `IO/UTF8.hs`) — `std::fs`, `std::io`, `std::env`; a temp-file crate if
// `agda-driver` needs one later. `Agda.Utils.HashTable` — `std::collections::HashMap`
// or `rustc_hash::FxHashMap` (already a workspace dependency), both already
// mutable in place, unlike Haskell's `IORef`-wrapped hash tables.
// `Agda.Utils.Hash` — `std::hash::Hash` + `rustc_hash::FxHasher`; this
// port's interface-file format is not byte-compatible with upstream's
// regardless, so there is no reason to match upstream's specific
// murmur64-based algorithm. `Agda.Utils.CallStack` (+ `CallStack/Base.hs`,
// `CallStack/Pretty.hs`) — see the "# Deviation" note in `impossible.rs`:
// `file!()`/`line!()`/`column!()` at the panic site already give the
// single-frame location upstream's common case renders; ported there
// rather than as a separate module since that is its only consumer.
//
// ## Subsumed by direct field/method access, or too small to centralize
//
// `Agda.Utils.Lens` (+ `Lens/Examples.hs`) — a 304-line hand-rolled
// van Laarhoven lens library. Every downstream crate in this port
// (`agda_syntax::common::support` included) accesses struct fields and
// calls methods directly instead; a general `Lens` abstraction has no
// consumer to justify porting speculatively — revisit only if a specific
// use site (e.g. generic field-updating code shared across many record
// types) actually needs one. `Agda.Utils.AssocList` — `Vec<(K, V)>` with
// direct iterator methods (`iter().find`, `retain`, ...), or a real
// `HashMap`/`BTreeMap` when lookups matter. `Agda.Utils.Map` — its
// `insertWithGood`/`forGood_`/`forWithKey_` exist only to help GHC inline
// across a closure boundary (a non-issue for LLVM/rustc, which already
// inlines `BTreeMap`/`HashMap` methods freely); `mapKeysMaybe`,
// `isSingleMap`, `partitionKeys`, `partitionMap` are one-liners over
// `Iterator`/`BTreeMap` methods at their (few) call sites.
// `Agda.Utils.Set` — `BTreeSet`/`HashSet`; `lookupKey` (find the stored
// copy of an `Eq`-equal element) is exactly `.get()` on either, already in
// `std`. `Agda.Utils.BoolSet` — a set of at most `{true, false}` is
// adequately (and more readably) represented inline as two `bool` fields
// or a 2-bit flag set; not worth a dedicated 180-line module.
// `Agda.Utils.Empty` — `std::convert::Infallible`, or a local
// zero-variant `enum Empty {}` at the one or two call sites that need it
// once `Agda.Syntax.Internal.Substitution'` lands.
// `Agda.Utils.AffineHole` — a 3-constructor "context with at most one
// hole" sum type with an `Applicative` instance; small enough, and with
// few enough consumers, to define locally in `agda-tc` where it is
// actually used (`Agda.TypeChecking.Free.Generic`) rather than centralize
// here ahead of that code existing.
//
// ## Genuine algorithms/types deferred, not dropped (revisit when a consumer exists)
//
// `Agda.Utils.RangeMap` — non-overlapping interval maps used for syntax
// highlighting; depends on annotated-highlighting infrastructure
// (`Agda.Interaction.Highlighting`) not yet ported. `agda_utils::range`
// (this crate) ports the underlying `Agda.Utils.Range` interval type
// (`overlapping`, `minus`, ...) already, so `RangeMap` itself is a smaller
// follow-up once highlighting exists. `Agda.Utils.DocTree` — a
// `Doc`-with-preserved-annotations tree for rendering; depends on an
// annotated pretty-printer (`Text.PrettyPrint.Annotated`-equivalent) not
// yet ported. `Agda.Utils.CompressedTrie` — built from `Agda.Utils.Trie`
// (owned by a different agent, still landing); revisit once `trie.rs` is
// stable and something actually needs the compression. `Agda.Utils.Benchmark`
// — see the deviation note in `time.rs`: real behaviour, but its
// `MonadBench` interface is monad-transformer-generic with no direct Rust
// shape yet and it has no consumer until `agda-driver` grows `--profile`
// support. `Agda.Utils.FileId` — a path<->small-id cache; already
// subsumed today by `agda_utils::file_name::AbsolutePath`, which *is* a
// 4-byte interned id for its path (see `file_name.rs`), so a second
// separate id-cache on top would add nothing right now — revisit only if
// interface-file serialization specifically wants a *sequential* id
// distinct from the interning table's. `Agda.Utils.Serialize` — the
// interface-file binary format; a from-scratch design task (this port will
// likely use `serde`, already a workspace dependency, rather than a
// line-by-line port of GHC-primop-level `Serialize`) that belongs with
// wherever interface-file I/O gets designed, not a mechanical translation.
//
// ## Out of scope for a general utility crate
//
// `Agda.Utils.GetOpt` — a from-scratch GNU-`getopt` port; `agda-cli`
// should use a real Rust argument-parsing crate instead of a hand-rolled
// one. `Agda.Utils.Haskell.Syntax` — an AST for a subset of GHC Haskell
// syntax, used by the `COMPILE GHC` foreign-pragma/Haskell-FFI backend;
// belongs with a Haskell compiler backend if/when this port grows one, not
// in a core utility crate. `Agda.Utils.Parser.MemoisedCPS` — memoisation
// specific to Agda's hand-rolled CPS parser combinators; the parser in
// this port (`agda_syntax::parser`, owned by other agents) has a different
// architecture, so this would have no consumer as written — revisit there
// if that parser needs equivalent memoisation.
//
// ## Type-level programming with no Rust analogue
//
// `Agda.Utils.TypeLevel`, `Agda.Utils.TypeLits`, `Agda.Utils.IndexedList`
// — `Constraint`-level type families, singleton type-level `Bool`s, and
// GADT-indexed lists. Rust's generics/const-generics are used directly at
// each call site that needs compile-time indexing instead of a shared
// type-level toolkit; see `agda_utils::with_default`'s deviation note for
// the one module in this crate that used `TypeLits` and how it was
// reshaped to use a runtime value instead.
//
// ## Not applicable to this port's target
//
// `Agda.Utils.Float` — logically-consistent IEEE-754-aware comparison for
// Agda's primitive `Float` semantics: a genuine algorithm, but with no
// consumer yet (no `Float` primitive evaluator exists in `agda-tc`);
// revisit alongside `Agda.Builtin.Float` support. `Agda.Utils.String` —
// `String`/`&str` plus `agda_utils::Symbol` (this crate's interner) cover
// every call site that mattered; the `IsString`-for-`List1 Char` instance
// and friends have no Rust equivalent worth a shim.
//
// This list, and the individual "why skipped" notes left in the modules
// ported in this crate, is maintained by whichever agent last triaged
// `Agda.Utils.*`; see `PORTING.md` for the porting conventions it follows.
