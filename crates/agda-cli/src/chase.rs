//! Parallel checking: `Agda.Interaction.Imports`' `TCWorkers`,
//! `wantsParallelChecking` and `chaseModule` (`Imports.hs:493-677`), and the
//! `--build-library` driver (`Agda.Interaction.BuildLibrary`).
//!
//! # What upstream does
//!
//! Under `-j` (`optParallelChecking /= Sequential`), `typeCheckMain` calls
//! `chaseModule` on the main module instead of `getInterface`.  `chaseModule`
//! parses the module, walks its declarations for `import`s (`foldDecl`,
//! prefix order) and calls itself on each, which forks one thread per module
//! the first time that module is reached (a shared map of `MVar`s
//! deduplicates); each thread waits for all of its imports, then runs the
//! ordinary `getInterface` for its module, in an isolated `TCState`, with
//! its imports already in the shared `DecodedModules`, and signals.  The
//! main module is checked last, in the calling thread.  An error in a worker
//! is put in its `MVar` and re-thrown by whoever waits on it.  The number of
//! threads that *run* at once is the number of capabilities, `N` of `-jN`
//! (`Main.hs:329`).  Each worker's `chaseMsg` lines carry the prefix
//! `(k/n) ` (`thisWorkerPrefix`, `eChasePrefix`) instead of the import-stack
//! indentation.
//!
//! # What this port does, and why it is the same thing
//!
//! A worker here is one thread, with a fresh set of thread-locals (every
//! piece of type-checker state in this port is per thread, so a thread *is*
//! an isolated `TCState`), that runs [`crate::pipeline::run`] on its module
//! in the [`Role::Worker`] role:
//!
//! * the module's import image is used if it is current (the same test an
//!   importer applies, `crate::imports::FileImports::current_image_of`), and
//!   otherwise the module is checked, with every import answered out of the
//!   image its own worker wrote;
//! * only the import image is written (`crate::iface::write`), the record an
//!   importer's run writes for a module of its cone, byte for byte;
//! * its warnings are printed as the module finishes
//!   (`reportWarningsForModule`), and kept, by image identity, for the final
//!   `printAccumulatedWarnings` ([`publish_report`]).
//!
//! The shared `DecodedModules` is the interface cache on disk: a worker
//! starts only after every import's worker has *returned*, and an image is
//! written by an atomic rename before its worker returns, so no worker can
//! read a half-written image.  It could not believe one either: every image
//! is read through every staleness test and section checksum of
//! `crate::imports::FileImports::from_interface`, which a torn or stale file
//! fails, and failing means checking from source, never accepting.
//!
//! **The verdict is never a worker's.**  When the workers are done, the main
//! module goes through exactly the run `-j1` makes, whose imports are now
//! answered out of the images the workers wrote.  A worker that failed for
//! any reason — an error, a refusal, a panic, a dependency that failed —
//! wrote no image, so that run checks the module from source in its cone and
//! reports what `-j1` reports.  So `-jN` can only change *how much* of the
//! cone the main run finds already done; what it decides is `-j1`'s.
//!
//! # Deviations from the Haskell original
//!
//! * The import graph is discovered before any worker starts, by parsing
//!   every module once ([`discover`]), rather than by each worker as it
//!   starts.  The set of modules and the order constraints are the same; the
//!   `n` of `(k/n)` is the final count from the start instead of growing (it
//!   is a progress estimate upstream too, `thisWorkerPrefix`).
//! * The primitive library is not chased: its modules are answered out of
//!   the shared primitive image cache by whichever run asks first, as at
//!   `-j1` (`crate::iface::prim_cache_root`).
//! * A worker is not run for a module whose imports it would resolve to other
//!   files than the main module's run does (a different project root): the
//!   main run checks it in its cone.  Upstream has one include path per
//!   session, so the question does not arise there.
//! * An interaction load (`Cmd_load` under `-j`, on the process's command
//!   line or the load's own options) chases its imports the same way.  Its
//!   workers run as a batch run's do; what they report (`chaseMsg`,
//!   `reportWarningsForModule`) is sent to the load's thread, which reports
//!   it as the load's running info as it arrives
//!   (`crate::push_running_info`), where upstream's workers call the
//!   session's interaction callback behind a lock.  Their number is the
//!   process's `-j`, which fixed the capabilities at startup.
//! * When interfaces may not be written (`--ignore-interfaces`,
//!   `--no-write-interfaces`) there is nothing for the workers to hand over,
//!   and the run is the sequential one.
//! * A worker starts only while the process's resident size leaves room
//!   ([`memory_admits`]).
//!
//! # Interface bytes
//!
//! A worker writes the image a run on its module alone writes, and an image
//! is a function of the module and its imports' images whoever writes it:
//! `agda_tc::serialise` lays the arena out by record (`graph::Canon`) and
//! writes case-tree branches in `NameId` order, so a `-j1` run that checks
//! the whole cone in one state writes the same bytes.  Measured over the
//! 118-module cone of stdlib's `Data.Nat.Properties`: `-j1`, `-j4` and one
//! process per module, 0 of 119 files differ; all 1185 of stdlib's under
//! `--build-library` at `-j1` and `-j4`.

#![cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]

use crate::options::{Invocation, Parallelism};
use agda_syntax::concrete as c;
use agda_syntax::position::Range;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex};

/// Which part of a parallel run this thread is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// The main module's run, or any run that is not parallel at all.
    Main,
    /// A `chaseModule` worker: checks one module in its import role.
    Worker,
}

thread_local! {
    static ROLE: Cell<Role> = const { Cell::new(Role::Main) };
    /// `eChasePrefix` (`TypeChecking/Monad/Base.hs:4657`).
    static CHASE_PREFIX: RefCell<Option<String>> = const { RefCell::new(None) };
    /// What a worker leaves for its scheduler: the identity of the import
    /// image of its module that is current at the end of its run.
    static WORKER_IMAGE: Cell<Option<u64>> = const { Cell::new(None) };
    /// Set for a run that only asks whether its module's import image is
    /// current ([`probing`]).
    static PROBE: Cell<bool> = const { Cell::new(false) };
    /// The importing statement's frame of the module a worker checks as its
    /// root (`eCall` of the forking `chaseModule`), which the root's own
    /// load does not record ([`report_call`]).
    static REPORT_CALL: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// The frame a frameless warning of a root module's report carries
/// (`crate::iface::write_import`): the importing statement this worker's
/// module was reached by, `None` outside a worker.
pub fn report_call() -> Option<String> {
    REPORT_CALL.with(|c| c.borrow().clone())
}

/// Whether this run only asks whether its module's import image is current:
/// it stops there, having checked nothing.
pub fn probing() -> bool {
    PROBE.with(Cell::get)
}

/// This thread's [`Role`].
pub fn role() -> Role {
    ROLE.with(Cell::get)
}

/// Whether this thread is a worker.
pub fn is_worker() -> bool {
    role() == Role::Worker
}

/// `viewTC eChasePrefix`.
pub fn chase_prefix() -> Option<String> {
    CHASE_PREFIX.with(|p| p.borrow().clone())
}

/// A worker's module has an import image, `id`, that is current: what an
/// importer's run would load.
pub fn set_worker_image(id: u64) {
    WORKER_IMAGE.with(|c| c.set(Some(id)));
}

/// Each worker's own warning report (`reportWarningsForModule`'s blocks, the
/// module's `miWarnings`), by the identity of the image it wrote: what the
/// main run's `printAccumulatedWarnings` adds for an import it loaded from
/// that image (`stTCWarnings` holds every module's, `Imports.hs:1372`).
static REPORTS: Mutex<BTreeMap<u64, Vec<Keyed>>> = Mutex::new(BTreeMap::new());

/// One rendered warning of a report, with the sort key of its file
/// (`crate::warnings::file_key`, taken where the warning was raised: `Ord
/// RangeFile` compares the module name hash) beside its range and text.
pub type Keyed = (Option<u64>, Range, String);

/// Modules a worker has announced with `Checking`: `chaseMsg` is said once
/// per module and load, so the main run that checks such a module again
/// (because its worker failed) does not announce it a second time.
static ANNOUNCED: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// Whether a worker's run ended in an error or a refusal: upstream the
/// main module is then never reached (its `chaseModule` re-throws the
/// error while waiting on its imports), so it is never announced.
static ERRORED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// The modules an interaction session holds decoded when its load's workers
/// start (`crate::imports::decoded_sources`): upstream's workers start from
/// the session's `DecodedModules` (`wantsParallelChecking`), and a module
/// found there reports nothing (`loadDecodedModule`).  Empty otherwise.
static SESSION_DECODED: Mutex<Option<HashSet<(PathBuf, u64)>>> = Mutex::new(None);

/// Whether the interaction session whose load this worker serves holds `m`
/// decoded ([`SESSION_DECODED`]): its report is not printed again.
pub fn session_decoded(m: &crate::imports::Imported) -> bool {
    m.path.as_ref().is_some_and(|p| {
        SESSION_DECODED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .is_some_and(|set| crate::imports::decoded_in(set, p.as_path(), m.text_hash))
    })
}

/// Forget what an earlier interaction load of the session left of its `-j`
/// workers: upstream's `TCWorkers` are made afresh by each `typeCheckMain`
/// (`wantsParallelChecking`), and this process outlives one load.
pub fn reset_for_load() {
    REPORTS.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clear();
    ANNOUNCED.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clear();
    ERRORED.store(false, std::sync::atomic::Ordering::SeqCst);
    ROLE.with(|r| r.set(Role::Main));
    CHASE_PREFIX.with(|p| *p.borrow_mut() = None);
}

/// Keep a worker's report.
pub fn publish_report(id: u64, blocks: Vec<Keyed>) {
    if blocks.is_empty() {
        return;
    }
    REPORTS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .insert(id, blocks);
}

/// The report a worker kept for the image `id`.
pub fn report_of(id: u64) -> Option<Vec<Keyed>> {
    REPORTS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(&id)
        .cloned()
}

/// Record that a worker printed `Checking module`.
pub fn announce(module: &str) {
    ANNOUNCED
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .push(module.to_owned());
}

/// Whether a worker printed `Checking module` already.
pub fn announced(module: &str) -> bool {
    ANNOUNCED
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .iter()
        .any(|m| m == module)
}

/// `-jN`'s N: `setNumCapabilities` (`Main.hs:329-332`).  `None` for a
/// sequential run.
pub fn capabilities(inv: &Invocation) -> Option<usize> {
    let n = |p: Parallelism| match p {
        Parallelism::Sequential => None,
        Parallelism::Parallel(Some(n)) => Some(n.max(1)),
        Parallelism::Parallel(None) => {
            Some(std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get))
        }
    };
    let wanted = n(inv.agda.parallel_checking)?;
    // An interaction load: `wantsParallelChecking` reads the load's options
    // (`Cmd_load`'s own on top of the session's), but the capabilities are
    // the ones the process started with, one for a sequential process.
    Some(match inv.ragda.process_parallelism {
        Some(p) => n(p).unwrap_or(1),
        None => wanted,
    })
}

/// Whether a run can hand its workers' results over: it writes the
/// interface cache on disk.  See the module documentation.
pub fn can_chase(inv: &Invocation) -> bool {
    inv.ragda.dump.is_none()
        && crate::iface::Policy::read(inv).writes()
}

/* -------------------------------------------------------------------------- */
/* The import graph                                                           */
/* -------------------------------------------------------------------------- */

/// [`import_stmts`], each name with the `when scope checking the declaration
/// …` frame of its first import statement: what a module that statement
/// loads runs under (`crate::imports::Imported::imported_from`).
fn import_calls(decls: &[c::Declaration]) -> Vec<(String, String)> {
    import_stmts(decls).into_iter().map(|(n, d)| (n, call_text(&d))).collect()
}

/// `ScopeCheckDeclaration d`, printed: the frame an import statement's scope
/// check is in.
pub fn call_text(d: &c::Declaration) -> String {
    agda_syntax::scope::monad::ScopeCall::Declaration(agda_utils::List1::singleton(d.clone())).to_string()
}

/// `foldDecl` (`Syntax/Concrete/Generic.hs:312`) collecting `C.Import`s, in
/// prefix order: the dotted names, first occurrence only, each with its first
/// import statement.
///
/// An explicit stack: a declaration's nesting is user-sized.
pub fn import_stmts(decls: &[c::Declaration]) -> Vec<(String, c::Declaration)> {
    use c::Declaration as D;
    let mut out: Vec<(String, c::Declaration)> = Vec::new();
    // Slices still to visit, the next one on top; each is visited front to
    // back, so prefix order is kept by pushing the rest of the current slice
    // before the children of its head.
    let mut stack: Vec<&[c::Declaration]> = vec![decls];
    while let Some(ds) = stack.pop() {
        let Some((d, rest)) = ds.split_first() else { continue };
        stack.push(rest);
        let children: Option<&[c::Declaration]> = match d {
            D::Import(i) => {
                let n = i.name.to_string();
                if !out.iter().any(|(m, _)| *m == n) {
                    out.push((n, d.clone()));
                }
                None
            }
            D::Private(_, _, ds)
            | D::Abstract(_, ds)
            | D::InstanceB(_, ds)
            | D::InterleavedMutual(_, ds)
            | D::LoneConstructor(_, ds)
            | D::Mutual(_, ds)
            | D::Macro(_, ds)
            | D::Opaque(_, ds) => Some(ds),
            D::Module(_, m) => Some(&m.decls),
            D::Record(_, r) => Some(&r.decls),
            D::RecordDef(_, r) => Some(&r.decls),
            D::FunClause(f) => match &f.where_clause {
                c::WhereClause::NoWhere => None,
                c::WhereClause::AnyWhere(_, ds) => Some(ds),
                c::WhereClause::SomeWhere(_, w) => Some(&w.decls),
            },
            _ => None,
        };
        if let Some(ch) = children {
            stack.push(ch);
        }
    }
    out
}

/// Parse the file at `path` for [`discover`]: its declared module name (or
/// `None` for `module _` / no header) and its imports.  `None` when it does
/// not read or parse: the module's own check will say why.
fn parse_for_imports(inv: &Invocation, path: &Path) -> Option<(c::Module, Vec<(String, String)>)> {
    use agda_syntax::parser::grammar::module_parser_with_attributes_and_warnings;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;
    use agda_syntax::position::SrcFile;
    let bytes = std::fs::read(path).ok()?;
    let text = agda_utils::utf8::decode_text(&bytes)?;
    let text = match crate::pipeline::classify(&path.to_string_lossy()) {
        Ok(Some(ext)) => crate::pipeline::literate_layers(&text, ext, inv.agda.md_only_agda_blocks)
            .ok()?
            .0,
        Ok(None) => text,
        Err(()) => return None,
    };
    // No file is registered for this parse: its ranges are never shown.
    let (m, _) = module_parser_with_attributes_and_warnings(Lexer::new(
        SrcFile::NONE,
        &text,
        ParseFlags::DEFAULT,
    ));
    let (m, _) = m.ok()?;
    let imports = import_calls(&m.decls);
    Some((m, imports))
}

/// One module of the graph.
struct Node {
    dotted: String,
    path: PathBuf,
    /// Indices of the imports that are themselves nodes.
    deps: Vec<usize>,
    /// Whether a worker may check it; see the module documentation.
    chaseable: bool,
    /// The frame of the import statement that first named it
    /// ([`import_calls`]): the importer's `eCall` when its check began.
    call: Option<String>,
}

/// The graph under the modules `roots` import (and, for `--build-library`,
/// the roots themselves), in discovery order.
///
/// `resolver` is the main run's: every name is resolved as that run will
/// resolve it, so that a worker's image is the one it will look for.
fn discover(
    inv: &Invocation,
    resolver: &crate::imports::FileImports,
    roots: &[(String, PathBuf, Vec<(String, String)>)],
    roots_are_nodes: bool,
) -> (Vec<Node>, HashMap<String, usize>) {
    let mut nodes: Vec<Node> = Vec::new();
    let mut index: HashMap<String, usize> = HashMap::new();
    // (node, its imports' dotted names), still to be linked.
    let mut todo: VecDeque<(Option<usize>, Vec<(String, String)>)> = VecDeque::new();
    let add = |dotted: &str,
                   nodes: &mut Vec<Node>,
                   index: &mut HashMap<String, usize>,
                   todo: &mut VecDeque<(Option<usize>, Vec<(String, String)>)>,
                   call: Option<String>|
     -> Option<usize> {
        if let Some(&i) = index.get(dotted) {
            return Some(i);
        }
        let path = resolver.locate_dotted(dotted)?;
        // The primitive library: see the module documentation.
        if crate::pipeline::is_builtin_module_path(&path) {
            return None;
        }
        // A module that does not parse is the main run's to report.
        let (chaseable, imports) = match parse_for_imports(inv, &path) {
            Some((m, imports)) => {
                // A worker's own run roots its search at its own file; if
                // that would resolve one of its imports elsewhere, its image
                // would be checked against modules the main run does not use.
                let own = crate::imports::FileImports::new(&inv.agda.include_paths, &path, &m.name);
                let same = imports.iter().all(|(d, _)| own.locate_dotted(d) == resolver.locate_dotted(d));
                (same, imports)
            }
            None => (false, Vec::new()),
        };
        let i = nodes.len();
        nodes.push(Node { dotted: dotted.to_owned(), path, deps: Vec::new(), chaseable, call });
        index.insert(dotted.to_owned(), i);
        todo.push_back((Some(i), imports));
        Some(i)
    };
    for (dotted, _path, imports) in roots {
        if roots_are_nodes {
            add(dotted, &mut nodes, &mut index, &mut todo, None);
        } else {
            todo.push_back((None, imports.clone()));
        }
    }
    while let Some((from, imports)) = todo.pop_front() {
        for (d, call) in imports {
            if let Some(j) = add(&d, &mut nodes, &mut index, &mut todo, Some(call)) {
                if let Some(i) = from {
                    if !nodes[i].deps.contains(&j) {
                        nodes[i].deps.push(j);
                    }
                }
            }
        }
    }
    (nodes, index)
}

/* -------------------------------------------------------------------------- */
/* The workers                                                                */
/* -------------------------------------------------------------------------- */

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Waiting,
    Running,
    /// Its import image is current, with this identity.
    Done(u64),
    /// No image: its importers' runs check it from source.
    Failed,
}

struct Sched {
    status: Vec<Status>,
    /// How many of each node's deps are not `Done` yet.
    pending: Vec<usize>,
    ready: VecDeque<usize>,
    running: usize,
    /// `workerStarted`.
    started: usize,
}

/// `thisWorkerPrefix` (`Imports.hs:535`): `(k/n) `, `k` padded to the width
/// of `n`.
fn prefix(k: usize, n: usize) -> String {
    let (k, n) = (k.to_string(), n.to_string());
    format!("({}{k}/{n}) ", " ".repeat(n.len().saturating_sub(k.len())))
}

/// The stack a worker runs on: the pipeline's (see `crate::PIPELINE_STACK_BYTES`).
const WORKER_STACK_BYTES: usize = 256 * 1024 * 1024;

/// One worker: [`crate::pipeline::run`] on `path` in the worker role.
/// `Some` identity of its module's current import image, or `None`.
fn work(cmdline: &Invocation, path: &Path, prefix: String, call: Option<String>) -> Option<u64> {
    ROLE.with(|r| r.set(Role::Worker));
    REPORT_CALL.with(|c| *c.borrow_mut() = call);
    CHASE_PREFIX.with(|p| *p.borrow_mut() = Some(prefix));
    WORKER_IMAGE.with(|c| c.set(None));
    let mut inv = cmdline.clone();
    inv.agda.input_file = Some(path.to_path_buf());
    match crate::pipeline::run(&inv) {
        crate::pipeline::Outcome::Ok { stdout } => {
            // A worker of an interaction load: the module's report, as the
            // load's running info.
            if !stdout.is_empty()
                && !crate::route_report(1, stdout.strip_suffix('\n').unwrap_or(&stdout), crate::InfoKind::Report)
            {
                use std::io::Write as _;
                let out = std::io::stdout();
                let mut out = out.lock();
                let _ = out.write_all(stdout.as_bytes());
                let _ = out.flush();
            }
            WORKER_IMAGE.with(Cell::get)
        }
        // Whatever it was, the main run meets it again and says it as
        // `-j1` does.
        _ => {
            ERRORED.store(true, std::sync::atomic::Ordering::SeqCst);
            None
        }
    }
}

/// Whether another worker may start beside the ones running, as far as
/// memory goes: the process's resident size is under 60% of the
/// `crate::mem_guard` threshold (the process's own limit less its margin).
///
/// Not upstream, whose heap grows until the operating system stops it.  The
/// guards (`agda_tc::mem_guard`) read the whole process's resident size, so
/// under `-jN` they refuse (exit 86, never a kill) for all the workers
/// together; this keeps the workers from reaching them by running side by
/// side what would fit one at a time.  A worker that is refused anyway has
/// failed, and its module is checked again by the main run, alone.  With no
/// limit there is no test, as there is no guard.
fn memory_admits() -> bool {
    use agda_tc::mem_guard::{rss_bytes, threshold};
    match (threshold(), rss_bytes()) {
        (Some(t), Some(rss)) => rss < t / 10 * 6,
        _ => true,
    }
}

/* -------------------------------------------------------------------------- */
/* Sessions                                                                   */
/* -------------------------------------------------------------------------- */

/// What a worker keeps from one module to the next: one resolver and one
/// type-checker state, through which it checks each module it is given as
/// one run checks each module of its cone.
///
/// Upstream's workers share the interfaces already decoded
/// (`workerModules`, `Imports.hs:498`): a worker merges each import's
/// `Interface` into its own isolated state (`mergeInterface`) but never
/// decodes it again.  This port's decoded interfaces live in a state's own
/// arena (`agda_tc::syntax_internal::Terms`) and cannot be shared between
/// threads, so a worker that started every module afresh read and installed
/// its module's whole import cone again, once per module (Data.Nat.Properties'
/// cone at `-j4`: twice `-j1`'s instructions).  A session is the other way
/// to the same effect: each worker keeps its state, so each image is
/// installed at most once per worker, and the scheduler hands a worker the
/// modules whose imports it already holds.
///
/// # Why a session's images are the images
///
/// A session is a `-j1` run whose cone grows a module at a time: the
/// resolver loads each module as an import (`FileImports::load_root`), every
/// import of it out of an image written by a worker (all of them are done
/// before its job starts), and `crate::typecheck::ConeLoop` checks it in the
/// one state, writing its import image exactly as a `-j1` run writes the
/// image of every module of its cone (`crate::iface::write_import`).  A
/// `-j1` run's state also holds modules a module does not import when it is
/// checked; images are a function of the module and its imports' images
/// whatever else the state holds (see the module documentation, "Interface
/// bytes").  And the verdict is still never a session's: the main run
/// believes an image only through every staleness test and checksum.
struct Session {
    /// The resolver, which owns the session's cone check
    /// (`crate::typecheck::ConeCheck`): every module it loads is type checked
    /// (installed from its image, or checked and written) as it loads.
    imports: crate::imports::FileImports,
    /// Where each module the session checked from source wrote its image,
    /// filled by the writer, for [`crate::imports::FileImports::rebuild_from_image`].
    written: std::rc::Rc<std::cell::RefCell<Vec<(String, PathBuf)>>>,
    /// The nodes whose modules the state holds.
    held: Vec<bool>,
    /// How many modules it checked from source: what its state holds most
    /// of, and what [`SESSION_CHECKED_MAX`] bounds.
    checked: usize,
}

/// How many modules a session checks from source before it is dropped and
/// started afresh, which bounds what checking leaves in its arena.  Not
/// upstream, whose workers keep the decoded interfaces and nothing of a
/// module's check.
///
/// A session already takes each module it checked out of its state and
/// re-installs it from the image it wrote, by the `-j1` path's own code
/// (`crate::typecheck::ConeCheck::check_module`'s `ModuleCheckpoint`): no
/// meta, constraint or source-form definition of a checked module survives
/// its job.  What checking leaves is persistent-tier terms the image does
/// not reuse.  Measured on 1lab at `-j4` (peak cgroup memory): 9.5 GB with
/// this bound, 10.2 GB without it, 7.8 GB restarting every 4 modules (at
/// 1.7x the wall time); the rest is each session's own installed copy of
/// the images of its cones, which upstream's workers share.
const SESSION_CHECKED_MAX: usize = 96;

/// [`SESSION_CHECKED_MAX`], or `RAGDA_SESSION_MAX` for measuring it.
fn session_checked_max() -> usize {
    std::env::var("RAGDA_SESSION_MAX").ok().and_then(|s| s.parse().ok()).unwrap_or(SESSION_CHECKED_MAX)
}

/// What a session made of one job.
enum Job {
    /// The module's import image is current, with this identity.
    Done(u64),
    /// No image.
    Failed,
    /// Not a job a session takes ([`Session::job`]): checked by a fresh
    /// run ([`work`]); the session is dropped.
    Refused,
}

impl Session {
    /// A session whose resolver resolves every name as the main run's does
    /// (rooted at `anchor`, the main file or the library's first file).
    fn new(cmdline: &Invocation, anchor: &Anchor, count: usize) -> Option<Session> {
        let name = crate::imports::cqname_from_dotted(&anchor.name)?;
        let mut imports = crate::imports::FileImports::certifying(
            &cmdline.agda.include_paths,
            &anchor.path,
            &name,
            cmdline,
            anchor.importer.clone(),
        );
        imports.import_primitive_modules(anchor.importer.opt_load_primitives(), None);
        if anchor.library {
            imports.root_at_library();
        }
        // A run that could not preload the primitive modules writes no
        // image (`FileImports::writes_interfaces`): nothing to hand over.
        if !imports.may_write_any_interface() {
            return None;
        }
        agda_syntax::translation::concrete_to_abstract::reset_display_pragmas_seen();
        agda_syntax::translation::concrete_to_abstract::set_keep_display_pragmas(true);
        let written: std::rc::Rc<std::cell::RefCell<Vec<(String, PathBuf)>>> = Default::default();
        let (inv, log) = (cmdline.clone(), written.clone());
        // As `crate::pipeline`'s writer for the modules of a cone.
        let writer: crate::typecheck::OwnedImportWriter = Box::new(move |w: crate::typecheck::ImportWrite<'_>| {
            match crate::iface::write_import(&inv, &inv.agda.pragma_options.warning_words, &w) {
                Ok((written, bytes)) => {
                    crate::trace(
                        &inv,
                        &format!(
                            "import.iface: wrote {} ({} definition(s), {} bytes{})",
                            w.module.name,
                            written.definitions,
                            written.bytes,
                            if written.importable { "" } else { ", not importable" }
                        ),
                    );
                    if written.importable {
                        if let Some(p) = w.module.path.as_ref() {
                            log.borrow_mut().push((
                                w.module.name.clone(),
                                crate::iface::import_path_for(
                                    p.as_path(),
                                    crate::iface::fingerprint(&inv, &w.module.options),
                                ),
                            ));
                        }
                    }
                    written
                        .importable
                        .then(|| crate::typecheck::WrittenImage { id: written.image_id, bytes })
                }
                Err(why) => {
                    crate::trace(&inv, &format!("import.iface: not written for import {}: {why}", w.module.name));
                    None
                }
            }
        });
        imports.start_cone(crate::typecheck::ConeCheck::new(crate::typecheck::AuditMode::Batch, Some(writer)));
        Some(Session { imports, written, held: vec![false; count], checked: 0 })
    }

    /// Check `node`'s module (whose every import is done) in this session.
    fn job(&mut self, cmdline: &Invocation, nodes: &[Node], index: &HashMap<String, usize>, i: usize) -> Job {
        let _lib_cache = crate::libraries::LibCacheScope;
        let t0 = std::time::Instant::now();
        let dotted = nodes[i].dotted.as_str();
        let before = self.imports.loaded().len();
        REPORT_CALL.with(|c| *c.borrow_mut() = nodes[i].call.clone());
        let loaded = self.imports.load_root(dotted).is_some();
        REPORT_CALL.with(|c| *c.borrow_mut() = None);
        let Some(cone) = self.imports.cone() else { return Job::Refused };
        // `mergeInterface`'s confluence checks are scheduled over a whole
        // run's import graph (`crate::typecheck::merge_confluence_schedule`),
        // which a session does not have: the cone check holds.
        if cone.is_held() || cone.next() < self.imports.loaded().len() {
            if std::env::var_os("RAGDA_SESSION_STATS").is_some() {
                eprintln!(
                    "SESSION-REFUSED {dotted} held={} next={} loaded={}",
                    cone.is_held(),
                    cone.next(),
                    self.imports.loaded().len()
                );
            }
            return Job::Refused;
        }
        if !loaded {
            if std::env::var_os("RAGDA_SESSION_STATS").is_some() {
                eprintln!("SESSION-NOTLOADED {dotted}");
            }
            return Job::Failed;
        }
        let new = &self.imports.loaded()[before..];
        for m in new {
            if let Some(&k) = index.get(&m.name) {
                self.held[k] = true;
            }
            match m.from_image {
                None => self.checked += 1,
                // `loadInterfaceFile`'s `reportWarningsForModule`: a module
                // this job loaded from an image no worker of this run
                // reported reports what its image records.
                // Nor one the interaction session holds decoded
                // (`loadDecodedModule`, [`SESSION_DECODED`]).
                Some(id) => {
                    if report_of(id).is_none() && !session_decoded(m) {
                        print_report(id, m.image_report.iter().map(crate::warnings::ReportEntry::keyed).collect());
                    }
                }
            }
        }
        let n_new = new.len();
        // A later job's import, whose image records a module checked here,
        // is answered out of it on top of this check (`record_written`), and
        // the module's scope is rebuilt from its image, as every other
        // worker sees it.  If that fails, an import of it would load it
        // again into a state that holds it: the session is not used again.
        let written = std::mem::take(&mut *self.written.borrow_mut());
        let mut rebuilt = true;
        let ids: Vec<Option<u64>> = written.iter().map(|(n, _)| cone.image_id(n)).collect();
        for ((name, ifile), id) in written.iter().zip(ids) {
            let Some(id) = id else { continue };
            self.imports.record_written(name, id);
            rebuilt &= self.imports.rebuild_from_image(name, ifile, id);
        }
        let Some(cone) = self.imports.cone() else { return Job::Refused };
        let Some(id) = cone.image_id(dotted) else {
            if std::env::var_os("RAGDA_SESSION_STATS").is_some() {
                eprintln!("SESSION-NOIMAGE {dotted}");
            }
            return Job::Failed;
        };
        let report = self.module_report(cmdline, dotted, nodes[i].call.as_deref());
        if std::env::var_os("RAGDA_SESSION_STATS").is_some() {
            let st = cone.state();
            let flat: usize = st.mem_bytes().iter().map(|(_, b)| b).sum();
            eprintln!(
                "SESSION {dotted} new={n_new} time={:.3} checked={} loaded={} rss_mb={} flat_mb={} defs={} metas={} cache={:?} stash={:?} {}",
                t0.elapsed().as_secs_f64(),
                self.checked,
                self.imports.loaded().len(),
                agda_tc::mem_guard::rss_bytes().unwrap_or(0) >> 20,
                flat >> 20,
                st.definition_count(),
                st.meta_count(),
                self.imports.cache_stats(),
                crate::imports::stashed_scope_stats(),
                st.terms.census(),
            );
        }
        print_report(id, report);
        if !rebuilt {
            self.checked = usize::MAX;
        }
        Job::Done(id)
    }

    /// The module's own report, as a run that checks it in its cone renders
    /// an import's (`crate::pipeline`'s `IMPORT_BLOCKS`).
    fn module_report(&self, cmdline: &Invocation, dotted: &str, call: Option<&str>) -> Vec<Keyed> {
        let Some(m) = self.imports.loaded().iter().rev().find(|m| m.name == dotted) else {
            return Vec::new();
        };
        let Some(cone) = self.imports.cone() else { return Vec::new() };
        module_report(cmdline, m, cone, call)
    }
}

/// The report of the cone module `m`, as a run that checks it in its cone
/// renders an import's (`crate::pipeline`'s `IMPORT_BLOCKS`); `call` is the
/// frame it was checked under when its load did not record one.
fn module_report(
    cmdline: &Invocation,
    m: &crate::imports::Imported,
    cone: &crate::typecheck::ConeCheck,
    call: Option<&str>,
) -> Vec<Keyed> {
    let Some((slice, st)) = cone.module_warnings(&m.name) else {
        return Vec::new();
    };
    import_report(&cmdline.agda.pragma_options.warning_words, m, slice, st, call).iter().map(crate::warnings::ReportEntry::keyed).collect()
}

/// The report of the cone module `m` whose type-checker warnings are
/// `slice` of `st`, rendered as an importer's run prints it
/// (`reportWarningsForModule`): under the module's own warning mode with
/// the command line's `-W` words, and with `call` (the importing
/// statement's frame) on a warning raised with no frame of its own when
/// the load recorded none.  What an image of `m` records as its
/// `iWarnings`.
pub fn import_report(
    cmdline_words: &[String],
    m: &crate::imports::Imported,
    slice: &[agda_tc::monad::state::TCWarning],
    st: &agda_tc::monad::state::TCState,
    call: Option<&str>,
) -> Vec<crate::warnings::ReportEntry> {
    if slice.is_empty() && m.scope_warnings.is_empty() {
        return Vec::new();
    }
    // As `crate::pipeline::print_options_of`: a warning's printed terms
    // stand only if every `DISPLAY` pragma met has its display form.
    let terms_ok = agda_syntax::translation::concrete_to_abstract::display_pragmas_seen()
        <= st.pragma_display.installed + st.pragma_display.failed_log.len();
    let named: Vec<crate::warnings::Named> = slice
        .iter()
        .map(|w| {
            if terms_ok || w.terms == agda_tc::monad::state::PrintedTerms::No {
                crate::warnings::named_tc(&st.side, w)
            } else {
                crate::warnings::named_tc(&st.side, &w.clone().without_terms())
            }
        })
        .collect();
    let mut o = m.warning_options.clone();
    o.warning_words = cmdline_words.iter().cloned().chain(o.warning_words.iter().cloned()).collect();
    let ids = m
        .path
        .as_ref()
        .map(|p| vec![(p.clone(), agda_syntax::top_level_module_name::hash_dotted_module_name(&m.name).0)])
        .unwrap_or_default();
    crate::warnings::with_file_ids(ids, || {
        crate::warnings::module_report(&o, &[], &m.scope_warnings, &named, m.imported_from.as_deref().or(call))
    })
}


/// What roots each session: the main file (or the library's first file),
/// whose resolver every session's is, with its importer options.
struct Anchor {
    path: PathBuf,
    name: String,
    importer: crate::pipeline::ImporterOptions,
    /// `--build-library`'s: the root's options are the library's
    /// ([`library_root`]), and each module loaded at the root is one of its
    /// files (`crate::imports::FileImports::root_at_library`).
    library: bool,
}

/// The closure of each node's deps, as bit sets over the nodes.
fn cones(nodes: &[Node]) -> Vec<Vec<u64>> {
    let words = nodes.len().div_ceil(64);
    let mut out: Vec<Option<Vec<u64>>> = vec![None; nodes.len()];
    for root in 0..nodes.len() {
        // An explicit stack: the import graph is user-sized.
        let mut stack = vec![root];
        while let Some(&i) = stack.last() {
            if out[i].is_some() {
                stack.pop();
                continue;
            }
            let todo: Vec<usize> = nodes[i].deps.iter().copied().filter(|&d| out[d].is_none() && !stack.contains(&d)).collect();
            if !todo.is_empty() {
                stack.extend(todo);
                continue;
            }
            let mut c = vec![0u64; words];
            for &d in &nodes[i].deps {
                c[d / 64] |= 1 << (d % 64);
                if let Some(dc) = &out[d] {
                    for (w, x) in c.iter_mut().zip(dc) {
                        *w |= x;
                    }
                }
            }
            out[i] = Some(c);
            stack.pop();
        }
    }
    out.into_iter().map(|c| c.unwrap_or_else(|| vec![0; words])).collect()
}

/// How far each node is from the end of the run: the longest chain of
/// importers above it, counted in modules.  Starting the module with the
/// longest chain first is the list-scheduling rule for a critical path.  A
/// module's cost is not known before it is checked; replaying TypeTopology's
/// measured job times (4 workers / 8 workers), counting gives 199 / 122 s
/// against 198 / 104 s for the true costs, 203 / 130 s for first-ready-first
/// and 216 / 140 s for file sizes.  Explicit worklist.
fn heights(nodes: &[Node], dependents: &[Vec<usize>]) -> Vec<u64> {
    let weight: Vec<u64> = vec![1; nodes.len()];
    let mut h: Vec<Option<u64>> = vec![None; nodes.len()];
    for root in 0..nodes.len() {
        let mut stack = vec![root];
        while let Some(&i) = stack.last() {
            if h[i].is_some() {
                stack.pop();
                continue;
            }
            let todo: Vec<usize> =
                dependents[i].iter().copied().filter(|&d| h[d].is_none() && !stack.contains(&d)).collect();
            if !todo.is_empty() {
                stack.extend(todo);
                continue;
            }
            h[i] = Some(weight[i] + dependents[i].iter().filter_map(|&d| h[d]).max().unwrap_or(0));
            stack.pop();
        }
    }
    h.into_iter().zip(weight).map(|(x, w)| x.unwrap_or(w)).collect()
}

/// Run the workers for `nodes` on `n` threads, and return each node's
/// status.  `total` is the `n` of the `(k/n)` prefixes; `anchor` roots each
/// worker's session ([`Session::new`]).
fn run_workers(
    cmdline: &Invocation,
    nodes: &[Node],
    index: &HashMap<String, usize>,
    anchor: (&Path, &c::Module, bool),
    n: usize,
    total: usize,
) -> (Vec<Status>, usize) {
    run_workers_routed(cmdline, nodes, index, anchor, n, total, false)
}

/// [`run_workers`]; with `route`, for an interaction load: what the workers
/// report (`chaseMsg`, `reportWarningsForModule`) is not printed but sent to
/// this thread, which reports it as the load's running info as it arrives
/// (upstream's workers share the interaction output callback, behind a
/// lock, `wantsParallelChecking`).
fn run_workers_routed(
    cmdline: &Invocation,
    nodes: &[Node],
    index: &HashMap<String, usize>,
    anchor: (&Path, &c::Module, bool),
    n: usize,
    total: usize,
    route: bool,
) -> (Vec<Status>, usize) {
    let count = nodes.len();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (i, node) in nodes.iter().enumerate() {
        for &d in &node.deps {
            dependents[d].push(i);
        }
    }
    // The anchor file's own options: they say whether the primitive modules
    // are preloaded, as for the main run, and are the `current` side of the
    // options check of each module loaded at the root of a session.
    let anchor: Option<Anchor> = crate::pipeline::importer_options_of(cmdline, anchor.0, anchor.1).map(|importer| Anchor {
        path: anchor.0.to_path_buf(),
        name: anchor.1.name.to_string(),
        importer,
        library: anchor.2,
    });
    let cone = cones(nodes);
    let height = heights(nodes, &dependents);
    let mut sched = Sched {
        status: vec![Status::Waiting; count],
        pending: nodes.iter().map(|n| n.deps.len()).collect(),
        ready: VecDeque::new(),
        running: 0,
        started: 0,
    };
    // A module no worker may check fails at once, and so does everything
    // above it: its importers would otherwise be checked against a cone the
    // main run does not have.
    let mut failing: Vec<usize> = (0..count).filter(|&i| !nodes[i].chaseable).collect();
    while let Some(i) = failing.pop() {
        if sched.status[i] == Status::Failed {
            continue;
        }
        sched.status[i] = Status::Failed;
        failing.extend(dependents[i].iter().copied());
    }
    for i in 0..count {
        if sched.status[i] == Status::Waiting && sched.pending[i] == 0 {
            sched.ready.push_back(i);
        }
    }
    let state = Mutex::new(sched);
    let wake = Condvar::new();
    // The module a worker should take next: of the ready ones, the highest
    // ([`heights`]), and among those the one with the fewest imports its
    // session does not hold yet.
    let pick = |ready: &VecDeque<usize>, held: Option<&[bool]>| -> Option<usize> {
        let missing = |i: usize| -> usize {
            let Some(held) = held else { return 0 };
            cone[i]
                .iter()
                .enumerate()
                .map(|(w, bits)| {
                    let mut b = *bits;
                    let mut c = 0;
                    while b != 0 {
                        let t = b.trailing_zeros() as usize;
                        if !held[w * 64 + t] {
                            c += 1;
                        }
                        b &= b - 1;
                    }
                    c
                })
                .sum()
        };
        ready
            .iter()
            .enumerate()
            .min_by_key(|&(_, &i)| (std::cmp::Reverse(height[i]), missing(i)))
            .map(|(k, _)| k)
    };
    let worker = |_w: usize| {
        let mut session: Option<Session> = None;
        let mut no_session = false;
        let mut guard = state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        loop {
            // A worker beside others starts a module only while memory
            // allows, and gives its session back when it does not.
            let admit = guard.running == 0 || memory_admits();
            if !admit && session.is_some() {
                session = None;
            }
            let k = if admit { pick(&guard.ready, session.as_ref().map(|s| s.held.as_slice())) } else { None };
            let Some(k) = k else {
                if guard.running == 0 && guard.ready.is_empty() {
                    wake.notify_all();
                    break;
                }
                guard = wake.wait(guard).unwrap_or_else(std::sync::PoisonError::into_inner);
                continue;
            };
            let i = guard.ready.remove(k).expect("picked from ready");
            if guard.status[i] != Status::Waiting {
                continue;
            }
            guard.status[i] = Status::Running;
            guard.running += 1;
            guard.started += 1;
            let pre = prefix(guard.started, total);
            drop(guard);
            ROLE.with(|r| r.set(Role::Worker));
            CHASE_PREFIX.with(|p| *p.borrow_mut() = Some(pre.clone()));
            if session.is_none() && !no_session {
                session = anchor.as_ref().and_then(|a| Session::new(cmdline, a, count));
                no_session = session.is_none();
            }
            let r = match session.as_mut() {
                Some(s) => std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    s.job(cmdline, nodes, index, i)
                }))
                .unwrap_or_else(|_| {
                    // What the panic interrupted is not unwound (`Tc::scoped`
                    // restores nothing on a panic): the session is dropped.
                    session = None;
                    Job::Failed
                }),
                None => Job::Refused,
            };
            let r = match r {
                Job::Done(id) => {
                    // A session that checked many modules holds what checking
                    // them left in its arena: it starts afresh, and loads the
                    // next cone from images, which take a fraction of that.
                    if session.as_ref().is_some_and(|s| s.checked >= session_checked_max()) {
                        session = None;
                    }
                    Some(id)
                }
                Job::Failed => {
                    // Whatever it was, the main run meets it again and says
                    // it as `-j1` does.  A session that failed may hold a
                    // half-checked module: it is not used again.
                    session = None;
                    ERRORED.store(true, std::sync::atomic::Ordering::SeqCst);
                    None
                }
                Job::Refused => {
                    session = None;
                    // A panic is a failure like any other: the main run
                    // meets the module again.
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(cmdline, &nodes[i].path, pre, nodes[i].call.clone())))
                        .ok()
                        .flatten()
                }
            };
            guard = state.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            guard.running -= 1;
            match r {
                Some(id) => {
                    guard.status[i] = Status::Done(id);
                    for &j in &dependents[i] {
                        guard.pending[j] -= 1;
                        if guard.pending[j] == 0 && guard.status[j] == Status::Waiting {
                            guard.ready.push_back(j);
                        }
                    }
                }
                None => {
                    let mut failing = vec![i];
                    while let Some(k) = failing.pop() {
                        if matches!(guard.status[k], Status::Failed) {
                            continue;
                        }
                        guard.status[k] = Status::Failed;
                        failing.extend(dependents[k].iter().copied());
                    }
                }
            }
            wake.notify_all();
        }
        drop(guard);
        drop(session);
    };
    let (tx, rx) = std::sync::mpsc::channel::<crate::Routed>();
    std::thread::scope(|scope| {
        let worker = &worker;
        let mut handles = Vec::new();
        for w in 0..n.max(1) {
            let tx = route.then(|| tx.clone());
            if let Ok(h) = std::thread::Builder::new()
                .name(format!("TC worker {w}"))
                .stack_size(WORKER_STACK_BYTES)
                .spawn_scoped(scope, move || {
                    // Dropped with the thread's locals however it ends,
                    // which is what ends the loop below.
                    crate::route_running_info(tx);
                    worker(w);
                    crate::route_running_info(None);
                })
            {
                handles.push(h);
            }
        }
        // Until every worker is done.
        drop(tx);
        for (level, msg, kind) in rx {
            crate::push_running_info(level, msg, kind);
        }
        for h in handles {
            let _ = h.join();
        }
    });
    let s = state.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    (s.status, s.started)
}

/// `typeCheckMain`'s `chaseModule workers (srcModuleName src) (MainInterface
/// mode) (Just src)` up to the point where the main module itself is
/// checked: every import of the main module, transitively, by `-jN` workers.
/// Sets this thread's [`chase_prefix`] for the main module's own run.
///
/// `cmdline` is the invocation before the main file's own pragmas, which is
/// what an import is checked under (`crate::imports::Certifying`).
pub fn chase_main(cmdline: &Invocation, main: &Path, module: &c::Module) {
    let Some(n) = capabilities(cmdline) else { return };
    if is_worker() || !can_chase(cmdline) {
        return;
    }
    // An interaction load's workers check their modules as a batch run's
    // do (the import role has nothing of the editor's), and their running
    // info is the load's ([`run_workers`]).
    let mut workers_inv = cmdline.clone();
    workers_inv.ragda.interaction_load = false;
    workers_inv.ragda.interaction_highlighting = false;
    workers_inv.ragda.interaction_no_replay = false;
    let workers_inv = &workers_inv;
    *SESSION_DECODED.lock().unwrap_or_else(std::sync::PoisonError::into_inner) =
        cmdline.ragda.interaction_load.then(crate::imports::decoded_sources);
    let resolver = crate::imports::FileImports::new(&cmdline.agda.include_paths, main, &module.name);
    let roots = vec![(String::new(), main.to_path_buf(), import_calls(&module.decls))];
    let (nodes, index) = discover(workers_inv, &resolver, &roots, false);
    // The main module has a slot in `workerThreads` too.
    let total = nodes.len() + 1;
    let (status, started) = run_workers_routed(
        workers_inv,
        &nodes,
        &index,
        (main, module, false),
        n,
        total,
        cmdline.ragda.interaction_load,
    );
    let _ = status;
    if ERRORED.load(std::sync::atomic::Ordering::SeqCst) {
        use agda_syntax::concrete::name::IsNoName;
        announce(&if module.name.is_no_name() {
            crate::pipeline::root_name_module(main)
        } else {
            module.name.to_string()
        });
    }
    CHASE_PREFIX.with(|p| *p.borrow_mut() = Some(prefix(started + 1, total)));
}

/// The files of `--build-library`: every file with an Agda extension under
/// each `include:` directory, recursively, in `sort` order
/// (`BuildLibrary.hs:57`).  Directories are entered but not followed through
/// symbolic links, as `System.FilePath.Find` does.
pub fn library_files(includes: &[PathBuf]) -> Vec<PathBuf> {
    let mut out: Vec<String> = Vec::new();
    for root in includes {
        let mut stack = vec![root.clone()];
        while let Some(dir) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&dir) else { continue };
            for e in rd.flatten() {
                let p = e.path();
                let Ok(meta) = std::fs::symlink_metadata(&p) else { continue };
                if meta.is_dir() {
                    stack.push(p.clone());
                }
                let s = p.to_string_lossy().into_owned();
                if crate::pipeline::classify(&s).is_ok() {
                    out.push(s);
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out.into_iter().map(PathBuf::from).collect()
}

/// What `--build-library` checks each file with: the outcome of its run in
/// the worker role, which says nothing on success but what the module's
/// own `reportWarningsForModule` says.
pub enum Built {
    Ok,
    /// The run's outcome, to be reported as the whole command's.
    Failed(crate::pipeline::Outcome),
}


/// One run of [`crate::pipeline::run`] on `path` on this thread, in the
/// worker role: what `--build-library`'s `checkModule` does for one module.
/// `probe` asks only whether its import image is current and checks nothing.
fn run_here(cmdline: &Invocation, path: &Path, probe: bool) -> (crate::pipeline::Outcome, Option<u64>) {
    let mut inv = cmdline.clone();
    inv.agda.input_file = Some(path.to_path_buf());
    ROLE.with(|r| r.set(Role::Worker));
    PROBE.with(|p| p.set(probe));
    CHASE_PREFIX.with(|p| *p.borrow_mut() = None);
    WORKER_IMAGE.with(|c| c.set(None));
    let out = crate::pipeline::run(&inv);
    PROBE.with(|p| p.set(false));
    ROLE.with(|r| r.set(Role::Main));
    (out, WORKER_IMAGE.with(Cell::get))
}

/// Print a successful module run's report and say whether it succeeded.
fn settle(out: crate::pipeline::Outcome) -> Built {
    match out {
        crate::pipeline::Outcome::Ok { stdout } => {
            if !stdout.is_empty() {
                use std::io::Write as _;
                let o = std::io::stdout();
                let mut o = o.lock();
                let _ = o.write_all(stdout.as_bytes());
                let _ = o.flush();
            }
            Built::Ok
        }
        o => Built::Failed(o),
    }
}

/// `Agda.Interaction.BuildLibrary.buildLibrary`'s loop over `files`, either
/// sequentially (`checkModule Nothing`) or with workers (`checkModule (Just
/// w)`): every file is checked as an import (`getNonMainModuleInfo`), and the
/// first one, in `files` order, that does not check is the run's error.
///
/// Sequentially, each module is checked the way upstream checks an import
/// (`createInterfaceIsolated`, `Imports.hs:1184`): first `Checking M`, at
/// the depth of the import stack, then each of its imports that is not
/// current yet, the same way, then the module itself against their images.
/// Upstream does all of it in the run's one `TCState`, whose visited and
/// decoded modules (`getInterface`, `Imports.hs:808`; `getStoredInterface`'s
/// `stDecodedModules`, `Imports.hs:1006`) answer a module already checked or
/// loaded without decoding it again; here that is one [`LibraryChase`]: one
/// resolver and one cone check for the whole run, as a run of a file that
/// imports every module has, in which each file is loaded at the root and
/// its cone chased by the resolver itself.  So a module's image is the one
/// its own run writes whichever order the files come in, and is the image a
/// `-j` worker writes for it.
///
/// What the chase does not finish (a module that fails, or that it may not
/// check) is visited again by the loop below, module by module, from the
/// file it stopped in: each module that is still not current is checked in
/// a [`Sequential`] session, and failing that by a run of its own, which
/// reports what stopped it.  The chase is not used again after that.  When
/// interfaces may not be written there is nothing to hand over, and each
/// file is one run that checks its whole cone.
pub fn build_library(cmdline: &Invocation, files: &[PathBuf]) -> Built {
    if !can_chase(cmdline) {
        let mut library: Option<Option<crate::pipeline::ImporterOptions>> = None;
        for f in files {
            if let Built::Failed(o) = settle(run_here(cmdline, f, false).0) {
                return Built::Failed(o);
            }
            let m = parse_for_imports(cmdline, f).map(|(m, _)| m);
            if let Some(m) = m.as_ref() {
                let lib = library
                    .get_or_insert_with(|| crate::pipeline::importer_options_of(cmdline, f, &library_root(m)));
                if let Some(o) = library_edge(cmdline, lib.as_ref(), f, Some(m)) {
                    return Built::Failed(o);
                }
            }
        }
        return Built::Ok;
    }
    // Each file as the module it declares; one that does not parse, or is
    // not where its name says (`checkModuleName`), is checked on its own
    // below, which reports it.  Only the header is kept: its name and
    // `OPTIONS` are all that is read of it from here on.
    let parsed: Vec<(PathBuf, c::Module, Vec<(String, String)>)> = files
        .iter()
        .filter_map(|f| {
            parse_for_imports(cmdline, f).map(|(mut m, i)| {
                m.decls = Box::new([]);
                (f.clone(), m, i)
            })
        })
        .collect();
    // Every file of the library shares the library's include path, so one
    // resolver answers for all of them; the per-node test in [`discover`]
    // catches a file rooted elsewhere.
    let mut roots: Vec<(String, PathBuf, Vec<(String, String)>)> = Vec::new();
    if let Some((f0, m0, _)) = parsed.first() {
        let resolver = crate::imports::FileImports::new(&cmdline.agda.include_paths, f0, &m0.name);
        let mut seen = HashSet::new();
        for (f, m, imports) in &parsed {
            use agda_syntax::concrete::name::IsNoName;
            let dotted = if m.name.is_no_name() {
                crate::pipeline::root_name_module(f)
            } else {
                m.name.to_string()
            };
            if resolver.locate_dotted(&dotted).as_deref() == Some(f.as_path()) && seen.insert(dotted.clone()) {
                roots.push((dotted, f.clone(), imports.clone()));
            }
        }
    }
    let anchor = |f0: &PathBuf, m0: &c::Module| {
        crate::pipeline::importer_options_of(cmdline, f0, &library_root(m0)).map(|importer| Anchor {
            path: f0.clone(),
            name: m0.name.to_string(),
            importer,
            library: true,
        })
    };
    // The module-by-module loop's import graph: built at once under `-j`,
    // whose workers it schedules, and sequentially only once the chase has
    // stopped.
    let graph_of = |chased: &HashSet<String>| -> Graph {
        let Some((f0, m0, _)) = parsed.first() else { return Graph::default() };
        let resolver = crate::imports::FileImports::new(&cmdline.agda.include_paths, f0, &m0.name);
        let (nodes, index) = discover(cmdline, &resolver, &roots, true);
        let worked = match capabilities(cmdline) {
            Some(n) => {
                let total = nodes.len();
                run_workers(cmdline, &nodes, &index, (f0.as_path(), &library_root(m0), true), n, total).0
            }
            None => Vec::new(),
        };
        Graph::new(nodes, index, &worked, chased, capabilities(cmdline).is_none().then(|| anchor(f0, m0)))
    };
    let mut chased: HashSet<String> = HashSet::new();
    let (mut chase, mut graph) = match (capabilities(cmdline), parsed.first()) {
        (None, Some((f0, m0, _))) => (Some(LibraryChase { anchor: anchor(f0, m0), session: None }), None),
        _ => (None, Some(graph_of(&chased))),
    };
    let root_of: HashMap<&Path, &str> = roots.iter().map(|(d, f, _)| (f.as_path(), d.as_str())).collect();
    // The options every file is checked under before its own pragmas
    // (`buildLibrary`'s `stPragmaOptions`), and each file's module.
    let library = parsed.first().and_then(|(f0, m0, _)| crate::pipeline::importer_options_of(cmdline, f0, &library_root(m0)));
    let module_of: HashMap<&Path, &c::Module> = parsed.iter().map(|(f, m, _)| (f.as_path(), m)).collect();
    // `sequence_ checks`, in file order.
    for f in files {
        if graph.is_none() {
            // The file's cone, chased at once.
            let finished = match (chase.as_mut(), root_of.get(f.as_path())) {
                (Some(lc), Some(dotted)) => lc.check_file(cmdline, dotted, &mut chased),
                _ => false,
            };
            if !finished {
                // What is left of it is visited module by module, from here
                // on.
                chase = None;
                graph = Some(graph_of(&chased));
            }
        }
        if let Some(g) = graph.as_mut() {
            if let Err(o) = g.visit(cmdline, f) {
                return Built::Failed(o);
            }
        }
        if let Some(o) = library_edge(cmdline, library.as_ref(), f, module_of.get(f.as_path()).copied()) {
            return Built::Failed(o);
        }
    }
    Built::Ok
}

/// Where [`Graph`]'s loop has got to with a module.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seen {
    New,
    /// Announced, its imports being visited.
    Open,
    Done,
}

/// [`build_library`]'s module-by-module loop: the library's import graph,
/// what has been done with each module of it, and the [`Sequential`]
/// session (`None` under `-j`: each module the workers left is checked on
/// its own, as the main run of `-jN` does).
#[derive(Default)]
struct Graph {
    nodes: Vec<Node>,
    index: HashMap<String, usize>,
    by_path: HashMap<PathBuf, usize>,
    seen: Vec<Seen>,
    sequential: Option<Sequential>,
}

impl Graph {
    /// The loop over `nodes`, in which a module whose worker left a current
    /// image, or that the chase left one of (`chased`), is done: it would be
    /// answered out of that image, which is all a visit would find out.
    /// `anchor` roots the [`Sequential`] session, when there is one.
    fn new(
        nodes: Vec<Node>,
        index: HashMap<String, usize>,
        worked: &[Status],
        chased: &HashSet<String>,
        anchor: Option<Option<Anchor>>,
    ) -> Graph {
        let seen = (0..nodes.len())
            .map(|i| {
                if matches!(worked.get(i), Some(Status::Done(_))) || chased.contains(&nodes[i].dotted) {
                    Seen::Done
                } else {
                    Seen::New
                }
            })
            .collect();
        // As for the workers ([`run_workers`]): a module no session may
        // check, and everything above it, is its own run.
        let sequential = anchor.map(|anchor| {
            let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
            for (i, node) in nodes.iter().enumerate() {
                for &d in &node.deps {
                    dependents[d].push(i);
                }
            }
            let mut own = vec![false; nodes.len()];
            let mut todo: Vec<usize> = (0..nodes.len()).filter(|&i| !nodes[i].chaseable).collect();
            while let Some(i) = todo.pop() {
                if !std::mem::replace(&mut own[i], true) {
                    todo.extend(dependents[i].iter().copied());
                }
            }
            Sequential { anchor, session: None, off: false, count: nodes.len(), own_run: own }
        });
        let by_path = nodes.iter().enumerate().map(|(i, n)| (n.path.clone(), i)).collect();
        Graph { nodes, index, by_path, seen, sequential }
    }

    /// One of `files`: its module, then each of its imports not done yet,
    /// depth first, each checked once its own imports are.  `Err` is the
    /// run's error.
    fn visit(&mut self, cmdline: &Invocation, f: &Path) -> Result<(), crate::pipeline::Outcome> {
        let Some(&root) = self.by_path.get(f) else {
            return match settle(run_here(cmdline, f, false).0) {
                Built::Failed(o) => Err(o),
                Built::Ok => Ok(()),
            };
        };
        let (nodes, index, seen) = (&self.nodes, &self.index, &mut self.seen);
        // (node, next import to visit, depth): the import stack.
        let mut stack: Vec<(usize, usize, usize)> = vec![(root, 0, 0)];
        while let Some(&mut (i, ref mut next, depth)) = stack.last_mut() {
            if *next == 0 && seen[i] == Seen::New {
                // `getStoredInterface`: current, so loaded and not announced.
                if run_here(cmdline, &nodes[i].path, true).1.is_some() {
                    seen[i] = Seen::Done;
                    stack.pop();
                    continue;
                }
                // `createInterface`'s `chaseMsg "Checking"`, at the depth of
                // the import stack; the module's own run will not say it again.
                if !announced(&nodes[i].dotted) {
                    // The path as the module's own run would print it
                    // (`absolute`: no `.` components).
                    let shown = agda_utils::AbsolutePath::new(&nodes[i].path)
                        .map_or_else(|_| nodes[i].path.to_string_lossy().into_owned(), |p| p.as_str().to_owned());
                    crate::chase_msg(cmdline, "Checking", &nodes[i].dotted, Some(&shown), depth);
                    announce(&nodes[i].dotted);
                }
                seen[i] = Seen::Open;
            }
            if seen[i] == Seen::Done {
                stack.pop();
                continue;
            }
            if let Some(&d) = nodes[i].deps.get(*next) {
                *next += 1;
                // A module still open is a cycle; its importer's run says so.
                if seen[d] == Seen::New {
                    stack.push((d, 0, depth + 1));
                }
                continue;
            }
            stack.pop();
            seen[i] = Seen::Done;
            // Every import of the module is done: the session checks it as
            // `createInterfaceIsolated` would, against the interfaces this
            // run already holds.
            if let Some(s) = self.sequential.as_mut() {
                if s.check(cmdline, nodes, index, i).is_some() {
                    continue;
                }
            }
            if let Built::Failed(o) = settle(run_here(cmdline, &nodes[i].path, false).0) {
                return Err(o);
            }
        }
        Ok(())
    }
}

/// What a `--build-library` session is rooted at: the library's first file
/// with none of its own `OPTIONS`, so that its options are the command
/// line's and the library's `flags:`.  Upstream's `buildLibrary` checks
/// every file with `stPragmaOptions` set from those alone
/// (`checkAndSetOptionsFromPragma libOpts`, `BuildLibrary.hs:54`, bracketed
/// per file by `getNonMainModuleInfo`), and those are the options
/// `getInterface` compares each module's against (`currentOptions`,
/// `addOptionsCompatibilityWarnings`, `Imports.hs:801,866`) and preloads the
/// primitive modules under (`importPrimitiveModules`, `BuildLibrary.hs:57`).
/// Rooting at the first file's own pragmas made every module whose options
/// that file's are not compatible with (`--with-K` under a
/// `--cubical-compatible` first file) a refusal in the session.
fn library_root(m0: &c::Module) -> c::Module {
    c::Module { pragmas: Box::new([]), ..m0.clone() }
}

/// `getInterface`'s `addOptionsCompatibilityWarnings currentOptions mi`
/// (`Imports.hs:866`, on every path, also for a module already visited or
/// answered from its interface) for one of `--build-library`'s files, with
/// `currentOptions` the library's (`library`), and `postCheckModule`
/// (`BuildLibrary.hs:107`), which drops the `InfectiveImport` warnings and
/// raises the rest: a file whose options do not keep a coinfective option
/// of the library's (a `--with-K` file under `flags: --without-K`) is an
/// error of the run, at its turn in `files` order.  `agda` 2.9.0 at `-j1`
/// rejects it with `[CoInfectiveImport]`; here, as for every options
/// incompatibility this port finds (`crate::imports::options_compatible`),
/// the run refuses.  (Under `-j` upstream's `checkModule (Just w)` goes
/// through `chaseModule` and never asks; rejecting there too keeps `-jN`'s
/// verdict `-j1`'s.)  `None` when the file passes, or did not parse (its own
/// run has reported it).
fn library_edge(
    cmdline: &Invocation,
    library: Option<&crate::pipeline::ImporterOptions>,
    f: &Path,
    m: Option<&c::Module>,
) -> Option<crate::pipeline::Outcome> {
    let m = m?;
    // A primitive module is not checked by `buildLibrary` at all.
    if crate::pipeline::is_builtin_module_path(f) {
        return None;
    }
    let refuse = |why: String| crate::pipeline::Outcome::Unsupported {
        stage: crate::pipeline::Stage::TypeCheck,
        detail: format!("--build-library: {}: {why} (CoInfectiveImport against the library's options)", f.display()),
    };
    let Some(library) = library else {
        return Some(refuse("the library's options could not be read".to_owned()));
    };
    let Some(own) = crate::pipeline::importer_options_of(cmdline, f, m) else {
        return Some(refuse("its options could not be read".to_owned()));
    };
    crate::imports::options_compatible(library, &own, false).err().map(refuse)
}

/// What `--build-library` keeps between the files of one sequential run:
/// upstream's single `TCState`, whose `stDecodedModules` and visited
/// modules (`getInterface`, `Imports.hs:808`) answer every module already
/// checked or loaded without decoding it again.  Here that is a [`Session`],
/// the state a `-j` worker keeps: each image is installed at most once per
/// session.  Nothing outlives the run.
struct Sequential {
    anchor: Option<Anchor>,
    session: Option<Session>,
    /// No session could be started (the anchor's options do not read, or
    /// the primitive modules do not preload): every module is its own run.
    off: bool,
    count: usize,
    /// The nodes checked by a run of their own.
    own_run: Vec<bool>,
}

impl Sequential {
    /// Check node `i`, whose every import is done, in the session.  `Some`
    /// identity of its current import image, having printed its report as
    /// its own run would; `None` when the session did not finish it, in
    /// which case the session is dropped (it may hold a half-checked module)
    /// and the caller runs the module on its own, which reports whatever
    /// stopped it exactly as before.
    fn check(&mut self, cmdline: &Invocation, nodes: &[Node], index: &HashMap<String, usize>, i: usize) -> Option<u64> {
        if self.off || self.own_run[i] {
            return None;
        }
        ROLE.with(|r| r.set(Role::Worker));
        CHASE_PREFIX.with(|p| *p.borrow_mut() = None);
        if self.session.is_none() {
            self.session = self.anchor.as_ref().and_then(|a| Session::new(cmdline, a, self.count));
            if self.session.is_none() {
                self.off = true;
                ROLE.with(|r| r.set(Role::Main));
                return None;
            }
        }
        let r = match self.session.as_mut() {
            Some(s) => match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.job(cmdline, nodes, index, i))) {
                Ok(j) => j,
                // The session the panic interrupted is dropped, half-updated.
                Err(_) => {
                    self.session = None;
                    Job::Failed
                }
            },
            None => Job::Refused,
        };
        ROLE.with(|r| r.set(Role::Main));
        match r {
            Job::Done(id) => {
                if self.session.as_ref().is_some_and(|s| s.checked >= session_checked_max()) {
                    self.session = None;
                }
                Some(id)
            }
            Job::Failed | Job::Refused => {
                self.session = None;
                None
            }
        }
    }
}
/// `reportWarningsForModule` for a module whose current import image is
/// `id`, as it finishes, and kept for the final `printAccumulatedWarnings`
/// ([`publish_report`]).
fn print_report(id: u64, report: Vec<Keyed>) {
    if report.is_empty() {
        return;
    }
    let text = report.iter().map(|(_, _, b)| b.as_str()).collect::<Vec<_>>().join("\n\n");
    // A worker of an interaction load: as the load's running info, the
    // same line.
    if crate::route_report(1, &format!("\n{text}"), crate::InfoKind::Report) {
        publish_report(id, report);
        return;
    }
    use std::io::Write as _;
    let out = std::io::stdout();
    let mut out = out.lock();
    let _ = write!(out, "\n{text}\n");
    let _ = out.flush();
    publish_report(id, report);
}

/// What a sequential `--build-library` checks the library's files through:
/// one resolver and one cone check for the whole run
/// (`crate::imports::FileImports::chase_library`), the state of a `-j1` run
/// of a file importing every module.  Each file is loaded at its root, and
/// the resolver chases its cone as that run's scope check does: each module
/// announced (`Checking`) as it starts, its imports loaded or checked under
/// it, then the module checked, its image written and its report printed.
/// It is never restarted: as in that run, each image is decoded at most
/// once, and what a module's check leaves is bounded by the cone check's
/// own reinstalling of each module from its image.
///
/// The chase stops at the first module that does not load or does not get a
/// current image, and at a cone check that cannot keep up with the loads;
/// then it is dropped for the rest of the run, and the module-by-module
/// loop of [`build_library`] takes over from the file it stopped in.
struct LibraryChase {
    anchor: Option<Anchor>,
    session: Option<Session>,
}

impl LibraryChase {
    /// Chase the file whose module is `dotted`, and its cone; every module
    /// the chase left with a current image is added to `current`.  Whether
    /// it finished: the module and its whole cone current, and the chase
    /// still going.
    fn check_file(&mut self, cmdline: &Invocation, dotted: &str, current: &mut HashSet<String>) -> bool {
        ROLE.with(|r| r.set(Role::Worker));
        CHASE_PREFIX.with(|p| *p.borrow_mut() = None);
        let finished = self.chase(cmdline, dotted, current);
        ROLE.with(|r| r.set(Role::Main));
        finished
    }

    fn chase(&mut self, cmdline: &Invocation, dotted: &str, current: &mut HashSet<String>) -> bool {
        let _lib_cache = crate::libraries::LibCacheScope;
        if self.session.is_none() {
            self.session = self.anchor.as_ref().and_then(|a| Session::new(cmdline, a, 0));
            let Some(s) = self.session.as_mut() else { return false };
            let inv = cmdline.clone();
            s.imports.chase_library(Box::new(move |m, cone| {
                let Some(id) = cone.image_id(&m.name) else { return false };
                match m.from_image {
                    None => print_report(id, module_report(&inv, m, cone, None)),
                    // Loaded from its image: what the image records
                    // (`loadInterfaceFile`), once.
                    Some(_) if report_of(id).is_none() => {
                        print_report(id, m.image_report.iter().map(crate::warnings::ReportEntry::keyed).collect());
                    }
                    Some(_) => {}
                }
                true
            }));
        }
        let Some(s) = self.session.as_mut() else { return false };
        let before = s.imports.loaded().len();
        let Ok(loaded) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.imports.load_root(dotted).is_some()))
        else {
            // The session the panic interrupted is dropped, half-updated.
            self.session = None;
            return false;
        };
        // Every image the writer put out is answered from already
        // (`FileImports::answer_from_written_images`).
        s.written.borrow_mut().clear();
        let Some(cone) = s.imports.cone() else { return false };
        current.extend(
            s.imports.loaded()[before..]
                .iter()
                .filter(|m| cone.image_id(&m.name).is_some())
                .map(|m| m.name.clone()),
        );
        let finished = loaded
            && !s.imports.chase_halted()
            && cone.next() == s.imports.loaded().len()
            && cone.image_id(dotted).is_some();
        if std::env::var_os("RAGDA_SESSION_STATS").is_some() {
            eprintln!(
                "LIBRARY-CHASE {dotted} finished={finished} loaded={} checked={} rss_mb={}",
                s.imports.loaded().len(),
                cone.next(),
                agda_tc::mem_guard::rss_bytes().unwrap_or(0) >> 20,
            );
        }
        finished
    }
}

/// `printAccumulatedWarnings` (`BuildLibrary.hs:96`) after `--build-library`:
/// every report this process kept, as one `Set TCWarning` in `Ord TCWarning`
/// order, under the banner; empty when nothing warned.
pub fn accumulated_warnings() -> String {
    let mut all: Vec<Keyed> = REPORTS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .values()
        .flatten()
        .cloned()
        .collect();
    all.sort_by(crate::warnings::cmp_keyed);
    all.dedup();
    if all.is_empty() {
        return String::new();
    }
    let body = all.iter().map(|(_, _, b)| b.as_str()).collect::<Vec<_>>().join("\n\n");
    format!("\n{}\n\n{body}\n", crate::warnings::delimiter("All done; warnings encountered"))
}

/// What [`set_worker_image`] recorded in this thread's run.
pub fn worker_image() -> Option<u64> {
    WORKER_IMAGE.with(Cell::get)
}
