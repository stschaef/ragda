//! Mirrors `Agda.Syntax.Position`.
//!
//! # Representation notes
//!
//! The Haskell `Range` is `Range !SrcFile (Seq IntervalWithoutFile)`, where
//! `SrcFile` is a lifted `Maybe RangeFile` holding an `AbsolutePath` (a boxed
//! `Text`) and a `Maybe TopLevelModuleName`.  A single-interval range therefore
//! costs a constructor, a finger tree node and several pointer hops, and every
//! node of the concrete and abstract syntax carries one.
//!
//! Here:
//!
//! * `AbsolutePath` is an interned 4-byte handle, so `SrcFile` is 4 bytes and
//!   comparing two source files is an integer comparison;
//! * the overwhelmingly common one-interval range is stored inline, with
//!   multi-interval ranges (produced only by `fuse`-ing non-adjacent ranges)
//!   behind a refcounted slice.
//!
//! The result is a 32-byte `Range` whose clone is a memcpy in the common case,
//! against roughly 100 bytes and several allocations upstream.  The observable
//! behaviour — the invariants below, and what `getRange`/`fuseRange` compute —
//! is unchanged.
//!
//! Upstream has since moved the same way, which is good corroboration: current
//! `Position.hs` introduces `IntervalWithoutFile' = IWF !Word64 !Word64 !Word64`
//! specifically to shrink intervals, described there as a "tolerably efficient
//! representation".  That lands on the same 24 bytes of payload this module
//! uses, but keeps it boxed inside a `Seq`, so the pointer chasing and the
//! per-range allocation remain.  We get the packing *and* the flat storage.
//!
//! # Invariants
//!
//! * [`Position::invariant`]: `pos`, `line` and `col` all count from 1.
//! * [`Interval::invariant`]: start and end satisfy the position invariant and
//!   `start <= end`.  The end position is *not* included in the interval.
//! * [`Range::invariant`]: the intervals are non-empty, in order, and
//!   consecutive-and-separated (no two of them touch or overlap).

use crate::top_level_module_name::boot::TopLevelModuleName;
use agda_utils::AbsolutePath;
use std::cmp::Ordering;
use std::sync::{Arc, OnceLock, RwLock};

/* -------------------------------------------------------------------------- */
/* Source files                                                               */
/* -------------------------------------------------------------------------- */

/// File information attached to a position, interval or range.
///
/// Corresponds to `RangeFile`.  Values are registered once in a global table
/// and referred to by [`SrcFile`] afterwards.
#[derive(Clone, Debug)]
pub struct RangeFile {
    /// The file's path.
    pub path: AbsolutePath,
    /// The file's top-level module name, if it is known.
    ///
    /// This is optional because `parseSource` has to build a `RangeFile`
    /// before it has parsed the module header.  The stored name never carries
    /// a range of its own (it is `killRange`d on construction), which keeps the
    /// `RangeFile` -> `Range` -> `SrcFile` cycle finite.
    pub name: Option<TopLevelModuleName<()>>,
}

/// A handle to a registered [`RangeFile`], or none.
///
/// `SrcFile` in the Haskell sources, there a strict `Maybe RangeFile`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct SrcFile(u32);

impl SrcFile {
    /// The absent source file, `Strict.Nothing`.
    pub const NONE: SrcFile = SrcFile(0);

    pub fn is_none(self) -> bool {
        self.0 == 0
    }

    pub fn is_some(self) -> bool {
        self.0 != 0
    }

    /// Register a source file, returning a handle for it.
    ///
    /// Like the Haskell `Eq`/`Ord` instances for `RangeFile`, files are
    /// identified by their top-level module name when they have one, so that
    /// the same module reached by two paths gets one handle.  Files without a
    /// module name are identified by path.
    pub fn register(file: RangeFile) -> SrcFile {
        let key = match &file.name {
            Some(n) => FileKey::Module(n.to_dotted_string()),
            None => FileKey::Path(file.path),
        };
        let registry = registry();
        {
            let guard = registry.read().unwrap();
            if let Some(&id) = guard.by_key.get(&key) {
                return id;
            }
        }
        let mut guard = registry.write().unwrap();
        if let Some(&id) = guard.by_key.get(&key) {
            return id;
        }
        let id = SrcFile(u32::try_from(guard.files.len() + 1).expect("too many source files"));
        guard.files.push(file);
        guard.by_key.insert(key, id);
        id
    }

    /// Convenience wrapper for [`SrcFile::register`].
    pub fn from_path(path: AbsolutePath) -> SrcFile {
        SrcFile::register(RangeFile { path, name: None })
    }

    /// The registered file, if any.
    pub fn get(self) -> Option<RangeFile> {
        if self.is_none() {
            return None;
        }
        let guard = registry().read().unwrap();
        guard.files.get(self.0 as usize - 1).cloned()
    }

    /// The file's path, if any.  `rangeFilePath` composed with `rangeFile`.
    pub fn path(self) -> Option<AbsolutePath> {
        self.get().map(|f| f.path)
    }

    /// The file's top-level module name, if it is known.
    pub fn module_name(self) -> Option<TopLevelModuleName<()>> {
        self.get().and_then(|f| f.name)
    }

    /// Attach (or replace) the top-level module name of this file, yielding a
    /// handle to the updated file.  Used by `parseSource` once the module
    /// header has been read.
    pub fn with_module_name(self, name: TopLevelModuleName<()>) -> SrcFile {
        match self.get() {
            None => self,
            Some(f) => SrcFile::register(RangeFile {
                path: f.path,
                name: Some(name),
            }),
        }
    }
}

#[derive(PartialEq, Eq, Hash)]
enum FileKey {
    Module(String),
    Path(AbsolutePath),
}

#[derive(Default)]
struct Registry {
    files: Vec<RangeFile>,
    by_key: rustc_hash::FxHashMap<FileKey, SrcFile>,
}

fn registry() -> &'static RwLock<Registry> {
    static REGISTRY: OnceLock<RwLock<Registry>> = OnceLock::new();
    REGISTRY.get_or_init(Default::default)
}

impl std::fmt::Debug for SrcFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.path() {
            None => f.write_str("<no file>"),
            Some(p) => write!(f, "{p:?}"),
        }
    }
}

impl std::fmt::Display for SrcFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.path() {
            None => Ok(()),
            Some(p) => f.write_str(p.as_str()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Positions                                                                  */
/* -------------------------------------------------------------------------- */

/// A point in the input, without file information.
///
/// `Position' ()` upstream.  All three fields count from 1.
#[derive(Clone, Copy, Debug)]
pub struct Position {
    /// Character offset, counting from 1.
    pub pos: u32,
    /// Line number, counting from 1.
    pub line: u32,
    /// Column number, counting from 1.
    pub col: u32,
}

impl Position {
    /// The first position in a file: position 1, line 1, column 1.
    pub const START: Position = Position {
        pos: 1,
        line: 1,
        col: 1,
    };

    pub const fn new(pos: u32, line: u32, col: u32) -> Position {
        Position { pos, line, col }
    }

    /// `positionInvariant`.
    pub fn invariant(&self) -> bool {
        self.pos > 0 && self.line > 0 && self.col > 0
    }

    /// Advance by one character.  `movePos`.
    ///
    /// A newline moves to the start of the next line; *every* other character,
    /// tabs included, advances the column by one.  Upstream `movePos` has
    /// exactly these two cases, and Agda's lexer rejects tabs in source anyway,
    /// so giving `\t` a tab-stop rule here would only desynchronise our
    /// columns from the ones in Agda's error messages.
    pub fn move_by(self, c: char) -> Position {
        match c {
            '\n' => Position {
                pos: self.pos + 1,
                line: self.line + 1,
                col: 1,
            },
            _ => Position {
                pos: self.pos + 1,
                line: self.line,
                col: self.col + 1,
            },
        }
    }

    /// Advance by every character of a string.  `movePosByString`.
    pub fn move_by_str(self, s: &str) -> Position {
        s.chars().fold(self, Position::move_by)
    }

    /// Back up by one character.  `backupPos`.
    ///
    /// Only sound when the character stepped over was not a newline, which is
    /// the only way the lexer uses it.
    pub fn backup(self) -> Position {
        Position {
            pos: self.pos - 1,
            line: self.line,
            col: self.col.saturating_sub(1).max(1),
        }
    }
}

/// Positions are compared by offset alone; line and column are derived
/// information kept only to improve error messages, exactly as upstream.
impl PartialEq for Position {
    fn eq(&self, other: &Self) -> bool {
        self.pos == other.pos
    }
}
impl Eq for Position {}
impl PartialOrd for Position {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Position {
    fn cmp(&self, other: &Self) -> Ordering {
        self.pos.cmp(&other.pos)
    }
}
impl std::hash::Hash for Position {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.pos.hash(state);
    }
}

/// `prettyLineColumn`: line and column separated by a **dot**.  Agda's error
/// messages use `12.5`, not `12:5`, and roughly 1800 golden `.err` files
/// compare that text byte for byte.
impl std::fmt::Display for Position {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.line, self.col)
    }
}

/// A position together with the file it points into.  `Position' SrcFile`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PositionWithFile {
    pub file: SrcFile,
    pub position: Position,
}

/// `Pretty (Position' (Strict.Maybe a))`: the file, a colon, then the
/// dot-separated line and column.
impl std::fmt::Display for PositionWithFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.file.path() {
            None => write!(f, "{}", self.position),
            Some(p) => write!(f, "{}:{}", p, self.position),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Intervals                                                                  */
/* -------------------------------------------------------------------------- */

/// A half-open interval: `end` is not included.  `IntervalWithoutFile`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Interval {
    pub start: Position,
    pub end: Position,
}

impl Interval {
    pub const fn new(start: Position, end: Position) -> Interval {
        Interval { start, end }
    }

    /// `posToInterval`: build an interval from two positions in either order.
    pub fn from_positions(p1: Position, p2: Position) -> Interval {
        if p1 <= p2 {
            Interval::new(p1, p2)
        } else {
            Interval::new(p2, p1)
        }
    }

    /// `intervalInvariant`.
    pub fn invariant(&self) -> bool {
        self.start.invariant() && self.end.invariant() && self.start <= self.end
    }

    /// `iLength`.
    pub fn length(&self) -> u32 {
        self.end.pos - self.start.pos
    }

    /// Do the two intervals touch or overlap, so that `fuse` would merge them
    /// into one rather than keeping them separate?
    fn adjacent_or_overlapping(self, other: Interval) -> bool {
        self.start.pos <= other.end.pos && other.start.pos <= self.end.pos
    }

    fn hull(self, other: Interval) -> Interval {
        Interval::new(self.start.min(other.start), self.end.max(other.end))
    }
}

/// `prettyInterval`.  Three shapes, and getting them right matters because
/// they are the location prefix of nearly every Agda diagnostic:
///
/// * a point (`start == end`):        `3.5`
/// * within one line:                 `3.5-14`
/// * spanning lines:                  `3.5-7.2`
impl std::fmt::Display for Interval {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.start.line, self.start.col)?;
        if self.start == self.end {
            return Ok(());
        }
        f.write_str("-")?;
        if self.start.line == self.end.line {
            write!(f, "{}", self.end.col)
        } else {
            write!(f, "{}.{}", self.end.line, self.end.col)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Ranges                                                                     */
/* -------------------------------------------------------------------------- */

/// A file name plus a sequence of consecutive, separated intervals in it.
///
/// See the module documentation for how this differs in representation (but
/// not behaviour) from the Haskell `Range'`.
#[derive(Clone, Default)]
pub enum Range {
    /// `NoRange`.
    #[default]
    None,
    /// The common case: exactly one interval.
    One { file: SrcFile, interval: Interval },
    /// Two or more intervals, in order.
    Many { file: SrcFile, seq: Arc<IvSeq> },
}

/// The interval sequence of a [`Range::Many`]: a leaf of intervals, or the
/// concatenation of two sequences that are disjoint and in order.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps the intervals in a `Data.Sequence.Seq`, and `fuseRanges`
/// leans on the fact that `Seq`'s `><` is `O(log(min(m,n)))` *and shares both
/// operands*: its first case, `iEnd e1 < iStart s2 -> is1 Seq.>< is2`, is the
/// overwhelmingly common one and costs upstream a couple of finger-tree nodes.
///
/// A flat `Arc<[Interval]>` cannot be concatenated without copying both sides,
/// and that made the range of a nested expression quadratic.  Every node of an
/// operator chain retains its own range, and the node at depth `d` covers `Θ(d)`
/// intervals, so `t ++ t ++ … ++ t` copied `4n²` intervals and kept `Θ(n²)` of
/// them alive.  Measured on a 2000-element chain: 16 000 050 intervals copied,
/// and 218 MB of the 513 MB peak RSS.
///
/// So a concatenation is kept as a *node*, exactly as `><` does, and is
/// flattened only when somebody actually asks for the interval list — which
/// over a whole compile is essentially only diagnostics and highlighting.  The
/// flattening is cached, so [`Range::intervals`] still hands out a
/// `&[Interval]` and no caller changes.  [`Range::start`] and [`Range::end`],
/// which *are* hot, read the cached endpoints and never flatten anything.
///
/// The intervals produced are the same ones, in the same order: the fast path
/// fires only when every interval of the left operand ends strictly before the
/// first interval of the right one begins, which is precisely when the old code
/// would have sorted them into that order and merged nothing.
pub struct IvSeq {
    /// How many intervals this sequence holds.
    n: u32,
    /// `iStart` of the first interval.
    start: Position,
    /// `iEnd` of the last interval.
    end: Position,
    node: IvNode,
    /// The flattened intervals.  Always populated for a [`IvNode::Leaf`];
    /// filled in on demand for a [`IvNode::Cat`].
    flat: OnceLock<Box<[Interval]>>,
}

enum IvNode {
    Leaf,
    /// Both sides are non-empty, and the left one ends strictly before the
    /// right one starts.  `is1 Seq.>< is2`.
    Cat(Arc<IvSeq>, Arc<IvSeq>),
    /// The two sides interleave, so the answer is their sorted union with
    /// touching and overlapping intervals merged.
    ///
    /// This is upstream's `outputLeftPrefix`/`fuseSome` case, and it is not
    /// rare: it is what fusing an infix operator's *own* range with the range
    /// of its two operands does, because the operator sits between them.  So a
    /// nested expression hits it once per level.
    ///
    /// Upstream gets away with walking both lists there because `Range`'s
    /// `Seq` field is **not** strict — `fuseRanges` returns `Range f (fuse is1
    /// is2)` with `fuse` unevaluated, and nothing forces it unless the
    /// intervals are actually printed.  Keeping the node unevaluated here is
    /// the same trick, and it is what stops an `n`-level nesting from being
    /// `Θ(n²)`.
    Merge(Arc<IvSeq>, Arc<IvSeq>),
}

/// Results at or below this many intervals are kept flat: a two-token fusion is
/// by far the commonest one, and a `Cat` node would cost more than the copy.
const FLAT_MAX: usize = 8;

impl IvSeq {
    /// A leaf holding intervals that already satisfy the range invariant.
    fn leaf(ivs: Box<[Interval]>) -> IvSeq {
        let (start, end) = (ivs[0].start, ivs[ivs.len() - 1].end);
        IvSeq {
            n: ivs.len() as u32,
            start,
            end,
            node: IvNode::Leaf,
            flat: OnceLock::from(ivs),
        }
    }

    /// `is1 Seq.>< is2`.  Precondition: `l.end.pos < r.start.pos`.
    fn cat(l: Arc<IvSeq>, r: Arc<IvSeq>) -> IvSeq {
        IvSeq {
            n: l.n + r.n,
            start: l.start,
            end: r.end,
            node: IvNode::Cat(l, r),
            flat: OnceLock::new(),
        }
    }

    /// The sorted union of two ranges' intervals, touching and overlapping
    /// ones merged.  Both inputs already satisfy the range invariant.
    fn merge(l: Arc<IvSeq>, r: Arc<IvSeq>) -> IvSeq {
        let start = if l.start.pos <= r.start.pos {
            l.start
        } else {
            r.start
        };
        let end = if l.end.pos >= r.end.pos { l.end } else { r.end };
        IvSeq {
            // An upper bound: the exact count is not known until the merge is
            // performed, and nothing needs it to be exact.
            n: l.n + r.n,
            start,
            end,
            node: IvNode::Merge(l, r),
            flat: OnceLock::new(),
        }
    }

    /// The intervals, flattening and caching the tree if needed.
    fn flat(&self) -> &[Interval] {
        if self.flat.get().is_none() {
            self.force_merges();
            if self.flat.get().is_none() {
                let _ = self.flat.set(self.gather());
            }
        }
        self.flat.get().expect("filled in just above")
    }

    /// Give every [`IvNode::Merge`] in this subtree a cached flattening,
    /// deepest first, so that [`IvSeq::gather`] only ever meets `Cat` nodes.
    ///
    /// Iterative in both passes: `Merge` nodes nest once per level of the
    /// user's expression.
    fn force_merges(&self) {
        let mut merges: Vec<&IvSeq> = Vec::new();
        let mut stack: Vec<&IvSeq> = vec![self];
        while let Some(s) = stack.pop() {
            if s.flat.get().is_some() {
                continue;
            }
            match &s.node {
                IvNode::Leaf => {}
                IvNode::Cat(l, r) => {
                    stack.push(l);
                    stack.push(r);
                }
                IvNode::Merge(l, r) => {
                    merges.push(s);
                    stack.push(l);
                    stack.push(r);
                }
            }
        }
        // A parent is pushed before its children, so walking backwards visits
        // children first.
        for s in merges.into_iter().rev() {
            if s.flat.get().is_some() {
                continue;
            }
            if let IvNode::Merge(l, r) = &s.node {
                let _ = s.flat.set(merge_intervals(&l.gather(), &r.gather()));
            }
        }
    }

    /// Concatenate the leaves of a `Cat` tree, in order.
    ///
    /// Precondition: [`IvSeq::force_merges`] has run, so every `Merge` below
    /// this node already has its flattening cached.
    fn gather(&self) -> Box<[Interval]> {
        let mut out: Vec<Interval> = Vec::with_capacity(self.n as usize);
        let mut stack: Vec<&IvSeq> = vec![self];
        while let Some(s) = stack.pop() {
            if let Some(f) = s.flat.get() {
                out.extend_from_slice(f);
                continue;
            }
            match &s.node {
                IvNode::Cat(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                IvNode::Leaf => unreachable!("a leaf is built with its intervals"),
                IvNode::Merge(..) => unreachable!("merges are forced first"),
            }
        }
        out.into_boxed_slice()
    }
}

/// The sorted union of two interval sequences, touching and overlapping
/// intervals merged into their hull.
///
/// This is what `fuse`'s general case used to do eagerly: concatenate, sort by
/// `(start, end)`, then coalesce.  Intervals with equal keys are equal, so a
/// two-way merge produces the same sequence the sort did.
fn merge_intervals(a: &[Interval], b: &[Interval]) -> Box<[Interval]> {
    let mut out: Vec<Interval> = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    let push = |out: &mut Vec<Interval>, iv: Interval| match out.last_mut() {
        Some(prev) if prev.adjacent_or_overlapping(iv) => *prev = prev.hull(iv),
        _ => out.push(iv),
    };
    while i < a.len() && j < b.len() {
        let (x, y) = (a[i], b[j]);
        if (x.start.pos, x.end.pos) <= (y.start.pos, y.end.pos) {
            push(&mut out, x);
            i += 1;
        } else {
            push(&mut out, y);
            j += 1;
        }
    }
    for &iv in &a[i..] {
        push(&mut out, iv);
    }
    for &iv in &b[j..] {
        push(&mut out, iv);
    }
    out.into_boxed_slice()
}

impl Drop for IvSeq {
    /// Dismantle the concatenation spine iteratively.
    ///
    /// The derived drop recurses once per `Cat`, and the spine is as deep as
    /// the user's expression is nested; that is exactly the shape that has
    /// overflowed the stack here before.
    fn drop(&mut self) {
        fn take(node: &mut IvNode, stack: &mut Vec<Arc<IvSeq>>) {
            match std::mem::replace(node, IvNode::Leaf) {
                IvNode::Cat(l, r) | IvNode::Merge(l, r) => {
                    stack.push(l);
                    stack.push(r);
                }
                IvNode::Leaf => {}
            }
        }
        let mut stack: Vec<Arc<IvSeq>> = Vec::new();
        take(&mut self.node, &mut stack);
        while let Some(a) = stack.pop() {
            // Only the last owner dismantles; the others just drop a refcount.
            if let Ok(mut s) = Arc::try_unwrap(a) {
                take(&mut s.node, &mut stack);
            }
        }
    }
}

impl Range {
    /// `noRange`.
    pub const NONE: Range = Range::None;

    /// A range covering a single interval.
    pub fn interval(file: SrcFile, interval: Interval) -> Range {
        Range::One { file, interval }
    }

    /// `intervalsToRange`: a file plus intervals that already satisfy the
    /// range invariant.
    pub fn from_intervals(file: SrcFile, intervals: Vec<Interval>) -> Range {
        match intervals.len() {
            0 => Range::None,
            1 => Range::One {
                file,
                interval: intervals[0],
            },
            _ => Range::Many {
                file,
                seq: Arc::new(IvSeq::leaf(intervals.into_boxed_slice())),
            },
        }
    }

    /// `posToRange`: the range between two positions in one file.
    pub fn from_positions(file: SrcFile, p1: Position, p2: Position) -> Range {
        Range::One {
            file,
            interval: Interval::from_positions(p1, p2),
        }
    }

    /// `beginningOfFile`: the range pointing at the very first character.
    pub fn beginning_of_file(file: SrcFile) -> Range {
        Range::One {
            file,
            interval: Interval::new(Position::START, Position::START),
        }
    }

    pub fn is_none(&self) -> bool {
        matches!(self, Range::None)
    }

    /// The file this range points into.  `rangeFile`.
    pub fn file(&self) -> SrcFile {
        match self {
            Range::None => SrcFile::NONE,
            Range::One { file, .. } | Range::Many { file, .. } => *file,
        }
    }

    /// The intervals making up this range, in order.  `rangeIntervals`.
    pub fn intervals(&self) -> &[Interval] {
        match self {
            Range::None => &[],
            Range::One { interval, .. } => std::slice::from_ref(interval),
            Range::Many { seq, .. } => seq.flat(),
        }
    }

    /// How many intervals this range has, without flattening anything.
    fn count(&self) -> usize {
        match self {
            Range::None => 0,
            Range::One { .. } => 1,
            Range::Many { seq, .. } => seq.n as usize,
        }
    }

    /// This range's intervals as a shareable sequence.
    fn seq(&self) -> Option<Arc<IvSeq>> {
        match self {
            Range::None => None,
            Range::One { interval, .. } => Some(Arc::new(IvSeq::leaf(Box::new([*interval])))),
            Range::Many { seq, .. } => Some(seq.clone()),
        }
    }

    /// The initial position, if any.  `rStart`.
    ///
    /// Reads the cached endpoint rather than the interval list, so it never
    /// flattens a concatenation; see [`IvSeq`].
    pub fn start(&self) -> Option<Position> {
        match self {
            Range::None => None,
            Range::One { interval, .. } => Some(interval.start),
            Range::Many { seq, .. } => Some(seq.start),
        }
    }

    /// The final position, if any.  `rEnd`.
    pub fn end(&self) -> Option<Position> {
        match self {
            Range::None => None,
            Range::One { interval, .. } => Some(interval.end),
            Range::Many { seq, .. } => Some(seq.end),
        }
    }

    /// `rangeToInterval`: the convex hull as a single interval, if non-empty.
    pub fn to_interval(&self) -> Option<Interval> {
        match (self.start(), self.end()) {
            (Some(s), Some(e)) => Some(Interval::new(s, e)),
            _ => None,
        }
    }

    /// `continuous`: the shortest contiguous range containing this one.
    pub fn continuous(&self) -> Range {
        match self.to_interval() {
            None => Range::None,
            Some(i) => Range::One {
                file: self.file(),
                interval: i,
            },
        }
    }

    /// `continuousPerLine`: remove gaps between intervals on the same line.
    pub fn continuous_per_line(&self) -> Range {
        let ivs = self.intervals();
        if ivs.len() < 2 {
            return self.clone();
        }
        let mut out: Vec<Interval> = Vec::with_capacity(ivs.len());
        for &iv in ivs {
            match out.last_mut() {
                Some(prev) if prev.end.line == iv.start.line => {
                    *prev = prev.hull(iv);
                }
                _ => out.push(iv),
            }
        }
        Range::from_intervals(self.file(), out)
    }

    /// `rightMargin`: conflate the range to its final position.
    pub fn right_margin(&self) -> Range {
        match self.end() {
            None => Range::None,
            Some(e) => Range::One {
                file: self.file(),
                interval: Interval::new(e, e),
            },
        }
    }

    /// `beginningOfFile :: Range -> Range` (`Position.hs:841`): the empty
    /// range at the *start of the file* this range's start is in, or no range
    /// for no range.  Not [`Range::beginning_of`], which stays at the range's
    /// own start.
    pub fn beginning_of_its_file(&self) -> Range {
        match self {
            Range::None => Range::None,
            _ => Range::beginning_of_file(self.file()),
        }
    }

    /// `beginningOf`: the empty range at this range's start.
    pub fn beginning_of(&self) -> Range {
        match self.start() {
            None => Range::None,
            Some(s) => Range::One {
                file: self.file(),
                interval: Interval::new(s, s),
            },
        }
    }

    /// `rangeInvariant`.
    pub fn invariant(&self) -> bool {
        let ivs = self.intervals();
        ivs.iter().all(Interval::invariant)
            && ivs
                .windows(2)
                // "consecutive and separated": strictly increasing with a gap.
                .all(|w| w[0].end.pos < w[1].start.pos)
    }

    /// `fuseRange`: the union of two ranges.
    ///
    /// Ranges in different files do not combine; the left one wins, as
    /// upstream's `Semigroup` instance does.
    pub fn fuse(&self, other: &Range) -> Range {
        match (self, other) {
            (Range::None, r) => r.clone(),
            (r, Range::None) => r.clone(),
            _ => {
                if self.file() != other.file() {
                    return self.clone();
                }
                // Upstream's first two cases, `iEnd e1 < iStart s2 -> is1 ><
                // is2` and its mirror image: the two ranges are disjoint and
                // already in order, so the answer is one concatenated after the
                // other with nothing merged.  This is the case that a nested
                // expression hits at every level, and it has to be `O(1)`; see
                // [`IvSeq`].
                let ends = |a: &Range, b: &Range| match (a.end(), b.start()) {
                    (Some(e), Some(s)) => e.pos < s.pos,
                    _ => false,
                };
                if ends(self, other) {
                    return Range::concat(self, other);
                }
                if ends(other, self) {
                    return Range::concat(other, self);
                }
                // The two interleave.  Record the merge and perform it only if
                // the intervals are ever asked for; see [`IvNode::Merge`].
                match (self.seq(), other.seq()) {
                    (Some(l), Some(r)) => Range::Many {
                        file: self.file(),
                        seq: Arc::new(IvSeq::merge(l, r)),
                    },
                    // Unreachable: both arms are non-`None` here.
                    _ => self.clone(),
                }
            }
        }
    }

    /// `a`'s intervals followed by `b`'s.  Precondition: both are non-empty, in
    /// the same file, and `a` ends strictly before `b` starts.
    fn concat(a: &Range, b: &Range) -> Range {
        let n = a.count() + b.count();
        if n <= FLAT_MAX {
            let mut v: Vec<Interval> = Vec::with_capacity(n);
            v.extend_from_slice(a.intervals());
            v.extend_from_slice(b.intervals());
            return Range::from_intervals(a.file(), v);
        }
        match (a.seq(), b.seq()) {
            (Some(l), Some(r)) => Range::Many {
                file: a.file(),
                seq: Arc::new(IvSeq::cat(l, r)),
            },
            // Unreachable given the precondition, but cheap to be total.
            _ => a.clone(),
        }
    }
}

impl PartialEq for Range {
    fn eq(&self, other: &Self) -> bool {
        self.file() == other.file() && self.intervals() == other.intervals()
    }
}
impl Eq for Range {}

impl PartialOrd for Range {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Range {
    fn cmp(&self, other: &Self) -> Ordering {
        self.file()
            .cmp(&other.file())
            .then_with(|| self.intervals().cmp(other.intervals()))
    }
}

impl std::hash::Hash for Range {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.file().hash(state);
        self.intervals().hash(state);
    }
}

impl std::fmt::Debug for Range {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Range::None => f.write_str("NoRange"),
            _ => write!(f, "Range {:?} {:?}", self.file(), self.intervals()),
        }
    }
}

/// `Pretty (Range' a)` is `maybe empty pretty (rangeToIntervalWithFile r)`:
/// a multi-interval range prints as the single interval **spanning** it, not as
/// a list of its parts.  An empty range prints as nothing at all.
impl std::fmt::Display for Range {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Some(iv) = self.to_interval() else {
            return Ok(());
        };
        if let Some(p) = self.file().path() {
            write!(f, "{p}:")?;
        }
        write!(f, "{iv}")
    }
}

/* -------------------------------------------------------------------------- */
/* The Range classes                                                          */
/* -------------------------------------------------------------------------- */

/// `HasRange`: things that carry a range.
pub trait HasRange {
    fn range(&self) -> Range;
}

impl HasRange for Range {
    fn range(&self) -> Range {
        self.clone()
    }
}

/// Range-polymorphic types are instantiated at `()` where range information is
/// deliberately absent, so the unit type needs the trivial instance upstream
/// gives it.
impl HasRange for () {
    fn range(&self) -> Range {
        Range::None
    }
}

impl HasRange for Interval {
    fn range(&self) -> Range {
        Range::One {
            file: SrcFile::NONE,
            interval: *self,
        }
    }
}

impl<T: HasRange> HasRange for Option<T> {
    fn range(&self) -> Range {
        self.as_ref().map_or(Range::None, HasRange::range)
    }
}

impl<T: HasRange> HasRange for Box<T> {
    fn range(&self) -> Range {
        (**self).range()
    }
}

impl<T: HasRange> HasRange for Vec<T> {
    /// Precondition, as upstream: the elements' ranges point to one file and
    /// are in order.
    fn range(&self) -> Range {
        fuse_ranges(self.iter().map(HasRange::range))
    }
}

/// `HasRange (List1 a)`.  `List1` derefs to a slice, which is enough for a
/// method call but not to satisfy a `T: HasRange` bound.
impl<T: HasRange> HasRange for agda_utils::List1<T> {
    fn range(&self) -> Range {
        get_range(&**self)
    }
}

impl<T: HasRange> HasRange for [T] {
    fn range(&self) -> Range {
        fuse_ranges(self.iter().map(HasRange::range))
    }
}

impl<A: HasRange, B: HasRange> HasRange for (A, B) {
    fn range(&self) -> Range {
        self.0.range().fuse(&self.1.range())
    }
}

/// `HasRange (Either a b)`.
impl<A: HasRange, B: HasRange> HasRange for Result<A, B> {
    fn range(&self) -> Range {
        match self {
            Ok(a) => a.range(),
            Err(b) => b.range(),
        }
    }
}

/// `SetRange`: things whose range can be replaced wholesale.
pub trait SetRange {
    fn set_range(self, r: Range) -> Self;
}

/// `KillRange`: replace every range inside by `noRange`.
///
/// Agda uses this to make interface files and serialised terms independent of
/// where they were written.
pub trait KillRange {
    fn kill_range(self) -> Self;
}

impl KillRange for Range {
    fn kill_range(self) -> Range {
        Range::None
    }
}

/// Range-polymorphic types are instantiated at `()` where range information is
/// deliberately absent, so the unit type needs the trivial instance upstream
/// gives it.
impl KillRange for () {
    fn kill_range(self) -> Self {}
}

impl<T: KillRange> KillRange for Option<T> {
    fn kill_range(self) -> Self {
        self.map(KillRange::kill_range)
    }
}

impl<T: KillRange> KillRange for Vec<T> {
    fn kill_range(self) -> Self {
        self.into_iter().map(KillRange::kill_range).collect()
    }
}

impl<T: KillRange> KillRange for Box<T> {
    fn kill_range(self) -> Self {
        Box::new((*self).kill_range())
    }
}

/// `fuseRanges` over a collection.
pub fn fuse_ranges(rs: impl IntoIterator<Item = Range>) -> Range {
    rs.into_iter()
        .fold(Range::None, |acc, r| acc.fuse(&r))
}

/// The range spanned by two things.  `fuseRange` on `HasRange` values.
pub fn fuse_range<A: HasRange, B: HasRange>(a: &A, b: &B) -> Range {
    a.range().fuse(&b.range())
}

/// `getRange`.
pub fn get_range<T: HasRange + ?Sized>(x: &T) -> Range {
    x.range()
}

/// `interleaveRanges`: merge two range-sorted sequences into one, and report
/// every pair that overlaps.
///
/// ```haskell
/// interleaveRanges :: forall a. (HasRangeWithoutFile a) => [a] -> [a] -> ([a], [(a,a)])
/// ```
///
/// Both inputs are assumed sorted by range.  An element of the first list is
/// emitted when it ends no later than the next element of the second starts,
/// and vice versa; when neither holds the two *overlap*, which is recorded,
/// and the one that starts earlier (ties broken by the earlier end) is emitted
/// first so that the merge still makes progress.
///
/// Its one caller is `parseLiterateWithComments`, which merges a literate
/// file's code tokens with its prose layers: an overlap there is a `{- … -}`
/// comment that swallowed a stretch of prose, i.e.
/// `OverlappingTokensWarning`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `go` is a `Writer`-monadic recursion over two lists; this is a
/// loop over two iterators.  The input is user-sized — one element per token
/// of the file — so the recursion is not an option.
///
/// `HasRangeWithoutFile` is not a separate trait here: [`Position`] carries no
/// file, and the two instantiations ([`crate::parser::tokens::Token`] and
/// [`crate::parser::literate::Layer`]) both derive their range from an
/// [`Interval`], whose [`HasRange`] is already file-free.  The algorithm only
/// ever compares [`Range::start`] and [`Range::end`], so a file would not
/// change its answer even if one were attached.
pub fn interleave_ranges<T: HasRange + Clone>(xs: Vec<T>, ys: Vec<T>) -> (Vec<T>, Vec<(T, T)>) {
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    let mut overlaps = Vec::new();
    let mut xs = xs.into_iter().peekable();
    let mut ys = ys.into_iter().peekable();
    loop {
        // `go [] as = return as` / `go as [] = return as`.
        if xs.peek().is_none() {
            out.extend(ys);
            return (out, overlaps);
        }
        if ys.peek().is_none() {
            out.extend(xs);
            return (out, overlaps);
        }
        let ra = xs.peek().expect("just checked").range();
        let rb = ys.peek().expect("just checked").range();
        // `Nothing < Just` in Haskell's `Ord (Maybe a)`, and `None < Some` in
        // Rust's, so an empty range behaves the same in both.
        let (ra0, ra1) = (ra.start(), ra.end());
        let (rb0, rb1) = (rb.start(), rb.end());
        if ra1 <= rb0 {
            out.push(xs.next().expect("just peeked"));
        } else if rb1 <= ra0 {
            out.push(ys.next().expect("just peeked"));
        } else {
            // `tell [(a,b)]`.
            overlaps.push((
                xs.peek().expect("just checked").clone(),
                ys.peek().expect("just checked").clone(),
            ));
            if ra0 < rb0 || (ra0 == rb0 && ra1 <= rb1) {
                out.push(xs.next().expect("just peeked"));
            } else {
                out.push(ys.next().expect("just peeked"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pos(p: u32, l: u32, c: u32) -> Position {
        Position::new(p, l, c)
    }

    fn iv(a: u32, b: u32) -> Interval {
        Interval::new(pos(a, 1, a), pos(b, 1, b))
    }

    #[test]
    fn range_is_compact() {
        // The whole point of the representation: an ordinary one-interval
        // range fits in 32 bytes and clones without allocating.
        assert!(std::mem::size_of::<Range>() <= 32, "{}", std::mem::size_of::<Range>());
        assert_eq!(std::mem::size_of::<Interval>(), 24);
        assert_eq!(std::mem::size_of::<SrcFile>(), 4);
    }

    #[test]
    fn move_by_treats_tabs_as_ordinary_characters() {
        let p = Position::START;
        assert_eq!(p.move_by('x'), pos(2, 1, 2));
        assert_eq!(p.move_by('\n').line, 2);
        assert_eq!(p.move_by('\n').col, 1);
        // Upstream `movePos` has no tab-stop rule: a tab is just a character.
        assert_eq!(p.move_by('\t').col, 2);
    }

    #[test]
    fn intervals_render_the_way_agda_prints_them() {
        // A point collapses to `line.col` with no dash at all.
        assert_eq!(Interval::new(pos(5, 3, 5), pos(5, 3, 5)).to_string(), "3.5");
        // Within one line, only the end column is repeated.
        assert_eq!(Interval::new(pos(5, 3, 5), pos(14, 3, 14)).to_string(), "3.5-14");
        // Across lines, the end gets its own line number.
        assert_eq!(Interval::new(pos(5, 3, 5), pos(40, 7, 2)).to_string(), "3.5-7.2");
    }

    #[test]
    fn positions_render_with_a_dot() {
        // `12.5`, not `12:5` -- the golden .err files compare this byte for byte.
        assert_eq!(pos(99, 12, 5).to_string(), "12.5");
    }

    #[test]
    fn a_multi_interval_range_prints_as_its_spanning_interval() {
        let f = SrcFile::NONE;
        let a = Interval::new(pos(1, 1, 1), pos(3, 1, 3));
        let b = Interval::new(pos(10, 2, 1), pos(12, 2, 3));
        let r = Range::from_intervals(f, vec![a, b]);
        assert_eq!(r.intervals().len(), 2);
        assert_eq!(r.to_string(), "1.1-2.3");
        assert_eq!(Range::None.to_string(), "");
    }

    #[test]
    fn move_by_str_counts_lines() {
        let p = Position::START.move_by_str("ab\ncd");
        assert_eq!((p.pos, p.line, p.col), (6, 2, 3));
    }

    #[test]
    fn positions_compare_by_offset_only() {
        assert_eq!(pos(3, 1, 3), pos(3, 99, 99));
        assert!(pos(3, 1, 1) < pos(4, 1, 1));
    }

    #[test]
    fn fusing_disjoint_ranges_keeps_them_separate() {
        let f = SrcFile::NONE;
        let r1 = Range::interval(f, iv(1, 2));
        let r2 = Range::interval(f, iv(5, 6));
        let r = r1.fuse(&r2);
        assert_eq!(r.intervals().len(), 2);
        assert!(r.invariant());
        assert_eq!(r.to_interval(), Some(iv(1, 6)));
    }

    #[test]
    fn fusing_touching_ranges_merges_them() {
        let f = SrcFile::NONE;
        let r = Range::interval(f, iv(1, 3)).fuse(&Range::interval(f, iv(3, 7)));
        assert_eq!(r.intervals(), &[iv(1, 7)]);
        assert!(r.invariant());
    }

    #[test]
    fn fusing_is_order_insensitive() {
        let f = SrcFile::NONE;
        let a = Range::interval(f, iv(5, 6));
        let b = Range::interval(f, iv(1, 2));
        assert_eq!(a.fuse(&b), b.fuse(&a));
    }

    #[test]
    fn no_range_is_the_unit_of_fusing() {
        let f = SrcFile::NONE;
        let r = Range::interval(f, iv(1, 2));
        assert_eq!(Range::None.fuse(&r), r);
        assert_eq!(r.fuse(&Range::None), r);
        assert!(Range::None.fuse(&Range::None).is_none());
    }

    /// `interleaveRanges`, exercised on bare [`Range`]s: they are their own
    /// `HasRange`, so the algorithm is visible without a token in the way.
    #[test]
    fn interleave_ranges_merges_disjoint_inputs_in_order() {
        let f = SrcFile::NONE;
        let r = |a, b| Range::interval(f, iv(a, b));
        let (out, overlaps) =
            interleave_ranges(vec![r(1, 2), r(5, 6)], vec![r(3, 4), r(7, 8)]);
        assert_eq!(out, vec![r(1, 2), r(3, 4), r(5, 6), r(7, 8)]);
        assert!(overlaps.is_empty());
    }

    #[test]
    fn interleave_ranges_reports_an_overlap_and_still_makes_progress() {
        let f = SrcFile::NONE;
        let r = |a, b| Range::interval(f, iv(a, b));
        // `1..9` swallows `3..4`: exactly the spanning-comment shape.
        let (out, overlaps) = interleave_ranges(vec![r(1, 9)], vec![r(3, 4)]);
        assert_eq!(overlaps, vec![(r(1, 9), r(3, 4))]);
        // Both elements are still emitted, earlier start first.
        assert_eq!(out, vec![r(1, 9), r(3, 4)]);
    }

    #[test]
    fn interleave_ranges_with_an_empty_side_is_the_identity() {
        let f = SrcFile::NONE;
        let r = |a, b| Range::interval(f, iv(a, b));
        let xs = vec![r(1, 2), r(3, 4)];
        let (out, overlaps) = interleave_ranges(xs.clone(), Vec::new());
        assert_eq!(out, xs);
        assert!(overlaps.is_empty());
        let (out, overlaps) = interleave_ranges(Vec::new(), xs.clone());
        assert_eq!(out, xs);
        assert!(overlaps.is_empty());
    }

    #[test]
    fn interleave_ranges_is_iterative_on_a_user_sized_input() {
        // 200k elements: a recursive `go` would overflow the stack here, and
        // the port forbids that on anything user-sized.
        let f = SrcFile::NONE;
        let n = 200_000u32;
        let xs: Vec<Range> = (0..n)
            .map(|i| Range::interval(f, iv(2 * i + 1, 2 * i + 2)))
            .collect();
        let ys: Vec<Range> = (0..n)
            .map(|i| Range::interval(f, iv(2 * n + 2 * i + 1, 2 * n + 2 * i + 2)))
            .collect();
        let (out, overlaps) = interleave_ranges(xs, ys);
        assert_eq!(out.len() as u32, 2 * n);
        assert!(overlaps.is_empty());
    }

    #[test]
    fn continuous_per_line_merges_only_within_a_line() {
        let f = SrcFile::NONE;
        let same_line = Interval::new(pos(1, 1, 1), pos(2, 1, 2));
        let also_line1 = Interval::new(pos(5, 1, 5), pos(6, 1, 6));
        let line2 = Interval::new(pos(9, 2, 1), pos(10, 2, 2));
        let r = Range::from_intervals(f, vec![same_line, also_line1, line2]);
        let c = r.continuous_per_line();
        assert_eq!(c.intervals().len(), 2);
    }
}
