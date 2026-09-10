//! Mirrors `Agda.Syntax.Concrete.Operators.Parser.Monad`, together with the
//! part of `Agda.Utils.Parser.MemoisedCPS` that it re-exports.
//!
//! This is the engine behind the mixfix parser: a memoising, continuation
//! passing parser following Johnson's *Memoization in Top-Down Parsing*, which
//! is what lets the generated grammar be left recursive (`_+_` at a given
//! precedence level is literally `postLefts ::= postLefts postLeft`) without
//! looping, and what keeps the whole thing polynomial rather than exponential.
//!
//! # What the algorithm does
//!
//! A parser is a function that, given the input, a position and a
//! *continuation*, calls the continuation once per way of parsing a prefix of
//! the input starting at that position.  There is no backtracking and no
//! result list threaded through the combinators; results are *pushed* to the
//! continuation as they are discovered.
//!
//! [`St::memoise`] wraps a parser in a table keyed by
//! `(position, `[`MemoKey`]`)`.  The first time a key is reached at a position
//! the body runs, and each result it produces is both recorded in the table and
//! forwarded to every continuation registered so far.  Every *later* time the
//! same key is reached at the same position the body is **not** re-run: the new
//! continuation is registered and immediately replayed against the results
//! recorded so far, and it will additionally be called for every result the
//! still-running body discovers later.  That last clause is what makes left
//! recursion work: the recursive call returns "nothing yet", the outer body
//! keeps going, and when it finally produces a result the recursive
//! continuation is woken up with it.
//!
//! # Complexity
//!
//! Let `n` be the number of tokens and `K` the number of distinct memoisation
//! keys (which is `3 + 2 * L` where `L` is the number of precedence levels that
//! the expression's name parts actually reach, so it is bounded by the size of
//! the grammar, not by `n`).
//!
//! * The body of a memoised parser runs **at most once per `(position, key)`
//!   pair**, so at most `K * n` times, each doing work proportional to the
//!   local alternatives of the grammar.
//! * The remaining cost is continuation deliveries: `Σ |results| * |conts|`
//!   over table entries.  Both factors are bounded by the number of distinct
//!   parses/uses at that point, exactly as upstream.
//!
//! Without the table each of the mutually recursive nonterminals would be
//! re-expanded once per enclosing alternative, which is exponential in the
//! number of precedence levels; that is the failure mode this module exists to
//! prevent, and the port keeps the table keyed and consulted identically.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's `Parser k r tok a` is `forall b. Array tok -> Pos -> (Pos -> a
//!   -> M [b]) -> M [b]`: the continuation *returns* the list of final results,
//!   and `parse` instantiates `b` with the top-level result type.  That `forall
//!   b` cannot be expressed by a Rust trait object.  We drop it: the final
//!   results are accumulated in [`St::results`] by the outermost continuation
//!   instead of being returned up the call chain.  This is the standard
//!   answer-type-monomorphisation of a CPS parser and produces the results in
//!   the same order (see the ordering notes on [`St::memoise`]).
//! * `Agda.Utils.Parser.MemoisedCPS` is not ported as a standalone reusable
//!   combinator library; the operator parser is its only client, and a
//!   combinator library built from `Rc<dyn Fn>` closures would allocate a
//!   closure per grammar node per parse.  Instead the grammar is written out
//!   directly as mutually recursive functions in
//!   [`super`](crate::concrete::operators), and this module supplies only the
//!   memo table those functions consult.  The memoisation *behaviour* — which
//!   is the part that matters for complexity and for which parses are found —
//!   is a line-by-line port of `memoise`.
//! * `ParserWithGrammar`, `doc`, `annotate` and `grammar` are not ported.  They
//!   exist only to pretty-print the generated grammar under the `DEBUG_PARSING`
//!   cabal flag; with the flag off (the default, and how every released Agda is
//!   built) `annotate` is the identity, `grammar` returns the empty document
//!   and `memoiseIfPrinting` is the identity.  We therefore also drop
//!   `memoiseIfPrinting`, whose one call site (`PreRightsK`) is *not* memoised
//!   when parsing; [`MemoKey::PreRightsK`] is kept so that the key space can be
//!   diffed against upstream.

use crate::fixity::PrecedenceLevel;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::rc::Rc;

/// A position in the token list.
///
/// Deviation: upstream uses an unboxed `Int#`.  A `u32` is enough — the input
/// is one `RawApp`, never a whole file — and halves the size of a table key.
pub type Pos = u32;

/* -------------------------------------------------------------------------- */
/* Memoisation keys                                                           */
/* -------------------------------------------------------------------------- */

/// `PrecedenceKey`: a precedence level, tagged with which of the two parsers
/// generated for that level is meant.
///
/// Upstream this is `PrecKey !Bool !PrecedenceLevel` with bidirectional
/// patterns `LeftPK` (`True`) and `RightPK` (`False`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PrecedenceKey {
    /// `True` in `PrecKey`, i.e. the `LeftPK` pattern: an *unrelated*
    /// operator, numbered rather than levelled.
    pub left: bool,
    /// The precedence level, or the operator's index among the unrelated
    /// operators when `left` is set.
    pub level: PrecedenceLevel,
}

impl PrecedenceKey {
    /// `LeftPK l`.
    pub const fn left(level: PrecedenceLevel) -> PrecedenceKey {
        PrecedenceKey { left: true, level }
    }

    /// `RightPK l`.
    pub const fn right(level: PrecedenceLevel) -> PrecedenceKey {
        PrecedenceKey { left: false, level }
    }
}

/// Memoisation keys.
///
/// Every memoised parser must be annotated with a *unique* key; parametrised
/// parsers must use distinct keys for distinct inputs.  The uniqueness
/// obligation is upstream's and is preserved here: `NodeK`/`PostLeftsK` are
/// parametrised by a [`PrecedenceKey`] that is distinct per precedence level,
/// and the three remaining keys name the three unparametrised nonterminals.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemoKey {
    /// One precedence level of the operator grammar (`mkP`).
    NodeK(PrecedenceKey),
    /// The left-recursive left-associative/postfix parser of a level.
    PostLeftsK(PrecedenceKey),
    /// The right-recursive right-associative/prefix parser of a level.
    ///
    /// Only used for printing upstream (`memoiseIfPrinting`); see the module
    /// deviation note.  Kept so the key space matches.
    PreRightsK(PrecedenceKey),
    /// The whole expression parser.
    TopK,
    /// Function application.
    AppK,
    /// Closed (nonfix) notations and atoms.
    NonfixK,
}

/* -------------------------------------------------------------------------- */
/* The parser state                                                           */
/* -------------------------------------------------------------------------- */

/// A continuation: what to do with one way of parsing a prefix of the input.
///
/// `G` is the read-only context (the generated grammar plus the input), `V` the
/// type of memoised values, and `T` the type this particular continuation
/// consumes.  Only `T == V` continuations can be stored in the table.
///
/// The context is *passed in* rather than captured, so that a continuation
/// never borrows the grammar and can live in the table.
pub type Cont<G, V, T> = Rc<dyn Fn(&G, &mut St<G, V>, Pos, &T)>;

/// One entry of the memo table.
struct Entry<G, V> {
    /// Results found so far, grouped by the position they end at.
    ///
    /// Deviation: upstream is `IntMap [r]` with results *prepended*, and the
    /// replay walks the map in ascending key order and each list head first.
    /// A `Vec` per position appended to and walked in reverse reproduces that
    /// order exactly without the `O(n)` prepend.
    results: BTreeMap<Pos, Vec<V>>,
    /// Continuations waiting on this entry, oldest first.
    ///
    /// Upstream prepends (`k : ks`) and walks head first; we append and walk in
    /// reverse.  The order is load bearing: see upstream's note `[Reverse ks?]`.
    conts: Vec<Cont<G, V, V>>,
}

/// The parser state: the memo table plus the accumulated top-level results.
pub struct St<G, V> {
    table: FxHashMap<(Pos, MemoKey), Entry<G, V>>,
    /// Complete parses of the whole input, in the order they were found.
    results: Vec<V>,
    /// The length of the input; a parse counts only if it ends here.
    n: Pos,
    _ctx: PhantomData<fn(&G)>,
}

impl<G, V> St<G, V> {
    /// A fresh state for an input of `n` tokens.
    pub fn new(n: Pos) -> St<G, V> {
        St {
            table: FxHashMap::default(),
            results: Vec::new(),
            n,
            _ctx: PhantomData,
        }
    }

    /// The length of the input.
    pub fn input_len(&self) -> Pos {
        self.n
    }

    /// The number of `(position, key)` pairs whose body has been run.
    ///
    /// Exposed for the complexity tests; there is no upstream counterpart.
    pub fn memo_entries(&self) -> usize {
        self.table.len()
    }
}

impl<G: 'static, V: Clone + 'static> St<G, V> {
    /// The continuation that accepts a complete parse.
    ///
    /// Upstream this is the lambda inside `parse`:
    /// `\j x -> if I# j == n then return [x] else return []`.
    pub fn accept(&self) -> Cont<G, V, V> {
        Rc::new(|_g, st, j, r| {
            if j == st.n {
                st.results.push(r.clone());
            }
        })
    }

    /// The complete parses found so far, in order.
    pub fn take_results(&mut self) -> Vec<V> {
        std::mem::take(&mut self.results)
    }

    /// Memoises a parser.  A line-by-line port of `MemoisedCPS.memoise`.
    ///
    /// `body` is the parser being wrapped; it is handed a continuation that
    /// records its results.  `k` is the continuation of *this* call.
    ///
    /// Note that, exactly as upstream, results are **not** checked for
    /// subsumption.  Parsing the empty string with `S ::= ε | ε` therefore
    /// succeeds twice — which is precisely the behaviour the ambiguity check in
    /// [`super`](crate::concrete::operators) relies on — and cyclic grammars
    /// such as `S ::= S | ε` do not terminate.  The generated operator grammar
    /// is never cyclic, because every alternative of a recursive nonterminal
    /// consumes at least one token before recursing.
    pub fn memoise(
        &mut self,
        g: &G,
        key: MemoKey,
        pos: Pos,
        k: Cont<G, V, V>,
        body: impl FnOnce(&G, &mut St<G, V>, Pos, Cont<G, V, V>),
    ) {
        let tk = (pos, key);
        match self.table.get_mut(&tk) {
            // Not seen yet: register `k`, then run the body.
            None => {
                self.table.insert(
                    tk,
                    Entry {
                        results: BTreeMap::new(),
                        conts: vec![k],
                    },
                );
                let record: Cont<G, V, V> = Rc::new(move |g, st, j, r| {
                    // Re-read the entry: `conts` may have grown while the body
                    // was running (that is exactly the left-recursive case).
                    let entry = st
                        .table
                        .get_mut(&tk)
                        .expect("memo entry disappeared while its body was running");
                    entry.results.entry(j).or_default().push(r.clone());
                    let ks: Vec<Cont<G, V, V>> = entry.conts.clone();
                    for k in ks.iter().rev() {
                        k(g, st, j, r);
                    }
                });
                body(g, self, pos, record);
            }
            // Seen: register `k` and replay the results found so far.  Any
            // further result will reach `k` through `record` above.
            Some(entry) => {
                entry.conts.push(k.clone());
                let rs: Vec<(Pos, V)> = entry
                    .results
                    .iter()
                    .flat_map(|(j, rs)| rs.iter().rev().map(move |r| (*j, r.clone())))
                    .collect();
                for (j, r) in &rs {
                    k(g, self, *j, r);
                }
            }
        }
    }
}
