//! The loaded-file cache (`Agda.TypeChecking.Monad.Caching`,
//! `LoadedFileCache` in `TypeChecking/Monad/Base.hs`), as far as it can be
//! seen: in the highlighting a reload prints.
//!
//! Under `--interaction` (`optGHCiInteraction`, not `--interaction-json`)
//! and `--caching` (the default), `createInterface` logs, for the loaded
//! module, every top-level declaration it checks together with the state
//! after it (`writeToCurrentLog`), and keeps the log across commands
//! (`stPersistLoadedFileCache`).  The next load of the same module reads the
//! log back (`readFromCachedLog`): a declaration equal to the next one logged
//! (`Eq A.Declaration`) is not checked again; the state after it is restored
//! (`restorePostScopeState`) and its highlighting is that state's
//! `stSyntaxInfo` restricted to its range (`printSyntaxInfo`), one chunk in
//! place of the chunks checking it printed, consuming none of the file's
//! tokens.  The first declaration that differs empties the log
//! (`cleanCachedLog`): it and everything after it are checked as on a first
//! load.
//!
//! This port checks every declaration again.  The type checker logs where
//! `checkDeclCached` reads and writes the cache's log
//! ([`agda_tc::interaction::highlighting::CacheMark`]), and the driver
//! replays the cache against the previous load's log while it replays the
//! highlighting ([`crate::interaction::interaction_top::Replay`]).
//!
//! A state's `stSyntaxInfo` is kept as the chain of merges that built it
//! ([`SynNode`]): the log of a load holds the state after each of its
//! declarations, and they share their prefixes.  A state this port could
//! not compute (a load whose highlighting was refused, or not logged) is
//! [`SynNode::Unknown`]; printing from one refuses the load.

use std::rc::Rc;

use agda_syntax::abstract_syntax::{self as a, ModuleName};
use agda_syntax::common::Erased;
use agda_syntax::top_level_module_name::TopLevelModuleName;

use crate::interaction::highlighting::precise::HighlightingInfo;

/// A state's `stSyntaxInfo`, as the merges that built it.
pub enum SynNode {
    /// What the load's scope checker's warnings left (`highlightWarning`).
    Base(HighlightingInfo),
    /// A state this port does not know.
    Unknown,
    /// `chunk <> prev` (`stSyntaxInfo `modifyTCLens` mappend chunk`).
    Merge(Rc<SynNode>, HighlightingInfo),
}

impl Drop for SynNode {
    /// Iterative: a chain is as long as a load has declarations.
    fn drop(&mut self) {
        let mut next = match self {
            SynNode::Merge(p, _) => Some(std::mem::replace(p, Rc::new(SynNode::Unknown))),
            _ => None,
        };
        while let Some(n) = next {
            next = match Rc::try_unwrap(n) {
                Ok(mut node) => match &mut node {
                    SynNode::Merge(p, _) => Some(std::mem::replace(p, Rc::new(SynNode::Unknown))),
                    _ => None,
                },
                Err(_) => None,
            };
        }
    }
}

/// `TypeCheckAction`.
#[derive(Clone)]
pub enum Action {
    /// `EnterSection Erased ModuleName A.Telescope`.
    EnterSection(Erased, ModuleName, a::Telescope),
    /// `LeaveSection ModuleName`.
    LeaveSection(ModuleName),
    /// `Decl A.Declaration`.
    Decl(Rc<a::Declaration>),
    /// `Pragmas PragmaOptions`, rendered.
    Pragmas(String),
}

/// One entry of the log: the action and the state after it.  Only a `Decl`
/// entry's state is ever restored, so only those keep one.
#[derive(Clone)]
pub struct Entry {
    pub action: Action,
    pub state: Option<Rc<SynNode>>,
}

/// `stLoadedFileCache`, between loads: `Nothing` until a load activates it.
#[derive(Clone, Default)]
pub enum FileCache {
    #[default]
    Nothing,
    /// `Just lfc`, its `lfcCached` (`lfcCurrent` is empty between loads).
    Just(LoadedFile),
}

#[derive(Clone)]
pub struct LoadedFile {
    /// The module the log is of (`cachingStarts`' `validateCache` compares
    /// the module of the fresh-name supply the first entry was logged with);
    /// `None` when not known.
    pub module: Option<TopLevelModuleName<()>>,
    pub entries: Rc<Vec<Entry>>,
    /// The log goes on past `entries` with entries this port does not know:
    /// the load that wrote it stopped where upstream's went on.
    pub unknown_tail: bool,
}

impl std::fmt::Debug for FileCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FileCache::Nothing => f.write_str("Nothing"),
            FileCache::Just(l) => write!(f, "Just({} entries, unknown tail: {})", l.entries.len(), l.unknown_tail),
        }
    }
}

impl FileCache {
    /// `cleanCachedLog`.
    pub fn cleaned(&self) -> FileCache {
        match self {
            FileCache::Nothing => FileCache::Nothing,
            FileCache::Just(l) => {
                FileCache::Just(LoadedFile { module: l.module.clone(), entries: Rc::new(Vec::new()), unknown_tail: false })
            }
        }
    }

    /// A cache nothing is known of: after a load whose log this port did not
    /// see.
    pub fn unknown() -> FileCache {
        FileCache::Just(LoadedFile { module: None, entries: Rc::new(Vec::new()), unknown_tail: true })
    }
}

/// What a read of the log found.
enum Read {
    /// `Nothing`.
    Nothing,
    Entry(Entry),
    /// An entry this port does not know.
    Unknown,
}

/// A frame of `checkDeclCached`, between its read and its write.
enum Frame {
    /// A `checkDeclCached` upstream does not run (inside a declaration taken
    /// from the cache, or inside an `ignoreChanges` one): nothing of it
    /// reads or writes the log.
    Nested,
    /// Taken from the cache: nothing it logs is printed; at its end the
    /// state is restored and its range of it printed.
    Hit { d: Rc<a::Declaration>, state: Option<Rc<SynNode>> },
    /// Checked.  `ignore_inner`: `checkDeclWrap`'s `ignoreChanges` (a record
    /// definition or a mutual block), under which the cache is local.
    Miss { d: Rc<a::Declaration>, ignore_inner: bool },
}

/// The cache while one load runs: `createInterface`'s reads and writes.
pub struct CacheRun {
    /// `optGHCiInteraction`: the Emacs front end.
    enabled: bool,
    /// The cache: `None` is `Nothing`.  Reading pops from `pos`.
    cache: Option<LoadedFile>,
    pos: usize,
    current: Vec<Entry>,
    frames: Vec<Frame>,
    /// The `Pragmas` mark was seen: the load reached `createInterface`'s type
    /// checking, so its log replaces the cache.
    started: bool,
    module: Option<TopLevelModuleName<()>>,
    /// Why the load's highlighting cannot be printed faithfully, if it
    /// cannot.
    pub refused: Option<String>,
}

impl CacheRun {
    pub fn new(enabled: bool, prev: &FileCache) -> CacheRun {
        CacheRun {
            enabled,
            cache: match prev {
                FileCache::Nothing => None,
                FileCache::Just(l) => Some(l.clone()),
            },
            pos: 0,
            current: Vec::new(),
            frames: Vec::new(),
            started: false,
            module: None,
            refused: None,
        }
    }

    fn refuse(&mut self, why: &str) {
        if self.refused.is_none() {
            self.refused = Some(why.to_owned());
        }
    }

    /// Inside a declaration taken from the cache: nothing is printed.
    pub fn dropping(&self) -> bool {
        self.frames.iter().any(|f| matches!(f, Frame::Hit { .. }))
    }

    /// Nothing reads or writes the log here.
    fn ignoring(&self) -> bool {
        self.frames
            .iter()
            .any(|f| matches!(f, Frame::Hit { .. } | Frame::Miss { ignore_inner: true, .. }))
    }

    /// `readFromCachedLog`.
    fn read(&mut self) -> Read {
        let Some(c) = &self.cache else { return Read::Nothing };
        if self.pos < c.entries.len() {
            self.pos += 1;
            Read::Entry(c.entries[self.pos - 1].clone())
        } else if c.unknown_tail {
            Read::Unknown
        } else {
            Read::Nothing
        }
    }

    /// `cleanCachedLog`.
    fn clean(&mut self) {
        if let Some(c) = &mut self.cache {
            self.pos = c.entries.len();
            c.unknown_tail = false;
        }
    }

    /// `writeToCurrentLog`: a no-op while the cache is `Nothing`.
    fn write(&mut self, action: Action, state: Option<Rc<SynNode>>) {
        if self.cache.is_some() {
            self.current.push(Entry { action, state });
        }
    }

    /// A read found an entry this port does not know: whether upstream took
    /// what follows from the cache cannot be decided.  The load's
    /// highlighting is refused, and what follows is known no better.
    fn unknown_read(&mut self, replay_state: &mut Rc<SynNode>) {
        self.refuse("a reload whose loaded-file cache holds what an earlier load this port did not follow left");
        *replay_state = Rc::new(SynNode::Unknown);
        self.clean();
    }

    /// The `Pragmas` mark: `activateLoadedFileCache`, `cachingStarts` and
    /// the first read and write (`Imports.hs:1438-1450`).
    pub fn pragmas(
        &mut self,
        module: &TopLevelModuleName<()>,
        opts: &str,
        caching: bool,
        imports_checked: bool,
        cache_reset: bool,
        state: &mut Rc<SynNode>,
    ) {
        if !self.enabled {
            return;
        }
        self.started = true;
        // `setIncludeDirs`' `resetAllState`: `stLoadedFileCache` is
        // `Nothing` again.
        if cache_reset {
            self.cache = None;
            self.pos = 0;
        }
        // `createInterfaceIsolated`'s `cleanCachedLog`, for each module the
        // load imported and type-checked.
        if imports_checked {
            self.clean();
        }
        self.module = Some(module.clone());
        // `activateLoadedFileCache`: `whenM enableCaching` makes a
        // `Nothing` cache `Just (LoadedFileCache [] [])`.
        if self.cache.is_none() && caching {
            self.cache = Some(LoadedFile { module: None, entries: Rc::new(Vec::new()), unknown_tail: false });
        }
        let Some(c) = &self.cache else { return };
        // `cachingStarts`' `validateCache`: a log of another module is stale.
        let has_entry = self.pos < c.entries.len() || c.unknown_tail;
        let same = c.module.as_ref().map(|m| m == module);
        if has_entry {
            match same {
                Some(true) => {}
                Some(false) => self.clean(),
                None => {
                    self.unknown_read(state);
                    self.write(Action::Pragmas(opts.to_owned()), None);
                    return;
                }
            }
        }
        // `case me of Just (Pragmas opts', _) | opts == opts' -> return ();
        //  _ -> cleanCachedLog`.
        match self.read() {
            Read::Entry(Entry { action: Action::Pragmas(o), .. }) if o == opts => {}
            Read::Unknown => self.unknown_read(state),
            _ => self.clean(),
        }
        self.write(Action::Pragmas(opts.to_owned()), None);
    }

    /// `checkDeclCached d` begins.
    pub fn decl_start(&mut self, d: &a::Declaration, state: &mut Rc<SynNode>) {
        if !self.enabled || self.ignoring() {
            self.frames.push(Frame::Nested);
            return;
        }
        let ignore_inner = matches!(d, a::Declaration::RecDef(..) | a::Declaration::Mutual(..));
        match self.read() {
            Read::Entry(Entry { action: Action::Decl(d2), state: s }) if *d2 == *d => {
                self.frames.push(Frame::Hit { d: d2, state: s });
            }
            Read::Unknown => {
                self.unknown_read(state);
                self.frames.push(Frame::Miss { d: Rc::new(d.clone()), ignore_inner });
            }
            _ => {
                self.clean();
                self.frames.push(Frame::Miss { d: Rc::new(d.clone()), ignore_inner });
            }
        }
    }

    /// `checkDeclCached d` ends: its write.  For a declaration taken from
    /// the cache, the state to restore and the range to print it in.
    pub fn decl_end(&mut self, state: &Rc<SynNode>) -> Option<(Option<Rc<SynNode>>, agda_syntax::position::Range)> {
        match self.frames.pop() {
            None | Some(Frame::Nested) => None,
            Some(Frame::Hit { d, state: s }) => {
                let r = agda_syntax::position::HasRange::range(&*d);
                self.write(Action::Decl(d), s.clone());
                Some((s, r))
            }
            Some(Frame::Miss { d, .. }) => {
                self.write(Action::Decl(d), Some(state.clone()));
                None
            }
        }
    }

    /// `checkDeclCached` of a section: its `EnterSection` read and write.
    pub fn section_enter(&mut self, erased: &Erased, name: &ModuleName, tel: &a::Telescope, state: &mut Rc<SynNode>) {
        if !self.enabled || self.ignoring() {
            return;
        }
        match self.read() {
            Read::Entry(Entry { action: Action::EnterSection(e2, m2, t2), .. })
                if e2 == *erased && m2 == *name && t2 == *tel => {}
            Read::Unknown => self.unknown_read(state),
            _ => self.clean(),
        }
        self.write(Action::EnterSection(erased.clone(), name.clone(), tel.clone()), None);
    }

    /// ... and its `LeaveSection` read and write.
    pub fn section_leave(&mut self, name: &ModuleName, state: &mut Rc<SynNode>) {
        if !self.enabled || self.ignoring() {
            return;
        }
        match self.read() {
            Read::Entry(Entry { action: Action::LeaveSection(m2), .. }) if m2 == *name => {}
            Read::Unknown => self.unknown_read(state),
            _ => self.clean(),
        }
        self.write(Action::LeaveSection(name.clone()), None);
    }

    /// The cache after the load: `cacheCurrentLog` (`finally_`, so also
    /// after a type error), or the previous one if the load never reached
    /// type checking.  `undecided`: this port stopped where upstream went
    /// on, so the log goes on with entries this port does not know.
    pub fn finish(self, prev: &FileCache, undecided: bool) -> FileCache {
        if !self.started {
            return prev.clone();
        }
        match self.cache {
            None => FileCache::Nothing,
            Some(_) => FileCache::Just(LoadedFile {
                module: self.module,
                entries: Rc::new(self.current),
                unknown_tail: undecided,
            }),
        }
    }
}
