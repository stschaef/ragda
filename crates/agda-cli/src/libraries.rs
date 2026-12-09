//! `Agda.TypeChecking.Monad.Options`' two readers of `.agda-lib` files:
//! `setLibraryPaths`, the half of `setCommandLineOptions'` that turns them
//! into include paths, and `getLibraryOptions`, which hands a *file* the
//! `flags:` of the project it lives in.
//!
//! # Why this module exists
//!
//! `agda_driver::interaction::library` is a complete port of
//! `Agda.Interaction.Library` — `findProjectRoot`, `getAgdaLibFile`,
//! `getDefaultLibraries`, `getInstalledLibraries`, `libraryIncludePaths`,
//! the `.agda-lib` parser, the error catalogue, 2318 lines with unit tests —
//! and until this module was written **nothing called any of it**.  The one
//! mention of the module anywhere outside itself was a string in
//! `main.rs`'s `--build-library` refusal.  A producer with no consumer is a
//! defect this project has paid for six times, and this one was load-bearing:
//! `ragda` silently ignored every project's `.agda-lib`, so a file that
//! `agda` resolves through its project library did not resolve at all.
//! `test/interaction/BeforeSpaces` is the measured instance — its
//! `import BehindSpaces` lives in `test/interaction/space in the path/`,
//! which is reachable only through `interaction.agda-lib`'s `include:`
//! field, and `ragda` reported `[FileNotFound]` where `agda` reports
//! `Checked`.
//!
//! # What upstream does, and where
//!
//! ```haskell
//! setCommandLineOptions' root opts = do
//!   incs <- case optAbsoluteIncludePaths opts of
//!     [] -> do opts' <- setLibraryPaths root opts
//!              let incs = optIncludePaths opts'
//!              setIncludeDirs incs root
//!              List1.toList <$> getIncludeDirs
//!     incs -> return incs
//!   ...
//!
//! setLibraryPaths root o = setLibraryIncludes =<< addDefaultLibraries root o
//!
//! addDefaultLibraries root o
//!   | not (null $ optLibraries o) || not (optUseLibs o) = pure o
//!   | otherwise = do
//!     (libs, incs) <- libToTCM $ getDefaultLibraries (filePath root) (optDefaultLibs o)
//!     return o{ optIncludePaths = incs ++ optIncludePaths o, optLibraries = libs }
//!
//! setLibraryIncludes o
//!   | not (optUseLibs o) = pure o
//!   | otherwise = do
//!     let libs = optLibraries o
//!     installed <- libToTCM $ getInstalledLibraries (optOverrideLibrariesFile o)
//!     paths     <- libToTCM $ libraryIncludePaths (optOverrideLibrariesFile o) installed libs
//!     return o{ optIncludePaths = paths ++ optIncludePaths o }
//! ```
//!
//! Three details of that are easy to get wrong and are each pinned by a test
//! below:
//!
//! * `root` is the **current working directory**, not the directory of the
//!   file being checked.  `setCommandLineOptions` computes it as
//!   `absolute =<< getCurrentDirectory`.  So the project whose `.agda-lib`
//!   supplies the include paths is the project you ran `agda` *in*.
//! * `--no-default-libraries` (`optDefaultLibs = False`) does **not** switch
//!   this off.  It only suppresses the fallback for a directory that has no
//!   `.agda-lib` at all — the `defaults` file and the `.` entry.  A project
//!   `.agda-lib` is honoured with or without it.  `--no-libraries`
//!   (`optUseLibs = False`) is the flag that switches the whole thing off,
//!   and both halves above test for it.
//! * a missing `~/.agda/libraries` is **not** an error:
//!   `getLibrariesFile Nothing` returns a `LibrariesFile` with
//!   `lfExists = False` and the readers return no libraries.  Only an
//!   explicit `--library-file` that does not exist raises.
//!
//! # `flags:`, and which files a library's flags reach
//!
//! An `.agda-lib` file has a `flags:` field whose options apply to every file
//! in the library.  Until 2026-09-16 this module **refused the whole
//! invocation** when any library it consulted carried a non-empty `flags:`,
//! because nothing applied them and checking under weaker options than `agda`
//! uses is a wrong accept.  [`library_options`] below is the port of
//! `getLibraryOptions`, so that refusal is gone and the flags are folded in
//! where upstream folds them — `crate::pragma::read`, ahead of the file's own
//! `{-# OPTIONS #-}` and behind the command line.
//!
//! Three things about *which* library reaches a file were measured against
//! `agda` 2.9.0 rather than assumed, because each was stated differently in
//! the brief that asked for this:
//!
//! * The rule is the **project root**, not `include:`.
//!   `getAgdaLibFilesWithoutTopLevelModuleName f` is
//!   `getAgdaLibFile (takeDirectory f)`, i.e. `findProjectConfig` walking
//!   *up* from the file's own directory to the nearest `.agda-lib`.  A file
//!   inside the project but under no `include:` root still gets the flags —
//!   measured: a project with `include: src` and `flags: --safe`, a file at
//!   `<project>/outside/O.agda` reached with `-i outside`, and `agda`
//!   reports `[SafeFlagTerminating]`.  A file with no `.agda-lib` at or
//!   above its directory gets none.
//! * It is the **checked file's** project, not the working directory's.  The
//!   working directory's `.agda-lib` supplies `include:` and `depend:`
//!   (`setLibraryPaths`); its `flags:` are not applied to anything by that
//!   path.
//! * A **`depend:`ed** library's `flags:` do *not* apply to the depending
//!   library's files.  Measured: library `dep` with `flags: --safe`, library
//!   `user` with `depend: dep` and no flags; `user`'s module carrying
//!   `{-# TERMINATING #-}` is accepted, while `dep`'s own module carrying a
//!   `postulate` is rejected with `[SafeFlagPostulate]` in the same run.
//!   Each file gets its own project's flags, including inside the import
//!   cone — which is why [`library_options`] is called once per module by
//!   `crate::imports::FileImports::load`, not once per invocation.
//!
//! What still refuses is a `flags:` this build cannot *honour*: an
//! unrecognised option is an `OptionError` exactly as it is for a file's own
//! pragma (measured: `flags: --nonsense-flag` gives
//! `p.agda-lib:1.1: error: [OptionError] Unrecognized option: --nonsense-flag`),
//! and an option this build accepts but does not implement is recorded as
//! unhonoured, which costs the file its certificate.  Neither drops the flag
//! and proceeds.

use std::path::{Path, PathBuf};

use agda_driver::interaction::library::{
    base::{LibCache, LibName, OptionsPragma},
    get_agda_lib_file, get_default_libraries, get_installed_libraries, library_include_paths,
};

use crate::options::Invocation;

thread_local! {
    /// `stLibCache` (`TypeChecking/Monad/Base.hs:1050`): the one library
    /// cache of a load.  Upstream keeps it in `TCState`, so every
    /// `findProjectConfig` of a load -- `setLibraryPaths`, the file's own
    /// `getLibraryOptions`, and each imported module's -- shares it and a
    /// directory is listed at most once.  This port had four caches (here,
    /// `pipeline::run`, `imports::FileImports`, `iface::cone_is_current`),
    /// so the ancestors of the working directory were listed up to once
    /// each: three listings of a 58K-entry `/tmp` per run of a file there.
    static LIB_CACHE: std::cell::RefCell<LibCache> = std::cell::RefCell::new(LibCache::new());
}

thread_local! {
    /// The library warnings (`libToTCM`'s `warnings $ fmap LibraryWarning
    /// warns`, `TypeChecking/Monad/Options.hs:131`) the library files read
    /// since the last [`take_library_warnings`] raised, rendered.  This port
    /// does not raise them as warnings; an interaction load that met one
    /// refuses rather than print its buffers without it.
    static LIB_WARNINGS: std::cell::RefCell<Vec<LibWarned>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// One `LibraryWarning` raised by reading a library file (`libToTCM`'s
/// `warnings $ fmap LibraryWarning warns`), with where it was raised.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibWarned {
    /// The source file whose `parseSource` read the library file
    /// (`getAgdaLibFiles`, under `setCurrentRange (beginningOfFile rf)`,
    /// `Imports.hs:206-210`), or `None` for a read with no range
    /// (`setLibraryPaths`).
    pub file: Option<PathBuf>,
    /// The library file the warning is about.
    pub lib: Option<PathBuf>,
    /// `libraryWarningName`.
    pub name: &'static str,
    /// `pretty lw` (`Pretty/Warning.hs:393`).
    pub text: String,
}

impl std::fmt::Display for LibWarned {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

fn note_library_warnings_at(ws: &[agda_driver::interaction::library::base::LibWarning], file: Option<&Path>) {
    use agda_driver::interaction::library::base::LibWarningKind;
    LIB_WARNINGS.with(|l| {
        l.borrow_mut().extend(ws.iter().map(|w| LibWarned {
            file: file.map(Path::to_path_buf),
            lib: w.0.as_ref().map(|p| p.file_pos.clone()),
            name: match w.1 {
                LibWarningKind::UnknownField(_) => "LibUnknownField",
            },
            text: w.to_string(),
        }))
    });
}

fn note_library_warnings(ws: &[agda_driver::interaction::library::base::LibWarning]) {
    note_library_warnings_at(ws, None);
}

/// Take (and clear) the library warnings noted since the last call.
pub fn take_library_warnings() -> Vec<LibWarned> {
    LIB_WARNINGS.with(|l| std::mem::take(&mut *l.borrow_mut()))
}

/// Note `ws` again, as raised now.
pub fn restore_library_warnings(ws: Vec<LibWarned>) {
    LIB_WARNINGS.with(|l| l.borrow_mut().extend(ws));
}

/// `resetState`'s fresh `stLibCache`: the next read of a library file reads
/// it, and raises its warnings, again.
pub fn clear_lib_cache() {
    LIB_CACHE.with(|c| *c.borrow_mut() = LibCache::new());
}

/// Run `f` with the load's library cache.  Not re-entrant: `f` must not
/// call back into this (the library readers it is for do not).
pub fn with_lib_cache<R>(f: impl FnOnce(&mut LibCache) -> R) -> R {
    LIB_CACHE.with(|c| f(&mut c.borrow_mut()))
}

/// Forget the library cache when dropped.  [`crate::pipeline::run`] holds
/// one: upstream's cache lives in the pre-scope state, which each load
/// starts afresh, so an `.agda-lib` edited between two `Cmd_load`s of an
/// interaction session is read again.
pub struct LibCacheScope;

impl Drop for LibCacheScope {
    fn drop(&mut self) {
        LIB_CACHE.with(|c| *c.borrow_mut() = LibCache::new());
    }
}

/// `buildLibrary`'s `libToTCM $ getAgdaLibFile cwd` (`BuildLibrary.hs:48`):
/// the `include:` directories of the one `.agda-lib` governing `cwd`, made
/// absolute against the library file's directory, or `None` when there is no
/// library ("No library found to build").
pub fn project_library_includes(cwd: &Path) -> Result<Option<Vec<PathBuf>>, String> {
    let (libs, warnings) = with_lib_cache(|cache| get_agda_lib_file(cwd, cache)).map_err(|e| render(&e))?;
    note_library_warnings(&warnings);
    let Some(lib) = libs.first() else { return Ok(None) };
    let dir = lib.file.parent().map_or_else(|| cwd.to_path_buf(), Path::to_path_buf);
    let dir = if dir.is_absolute() { dir } else { cwd.join(dir) };
    Ok(Some(
        lib.includes
            .iter()
            .map(|p| if p.is_absolute() { p.clone() } else { dir.join(p) })
            // `absolute`: no `.` components.
            .map(|p| p.components().filter(|c| *c != std::path::Component::CurDir).collect())
            .collect(),
    ))
}

/// `setLibraryPaths root opts`, with `root` the current working directory.
///
/// Prepends the project's and the requested libraries' include paths to
/// `inv.agda.include_paths`, exactly as upstream prepends them to
/// `optIncludePaths`, and records the project's `depends:` in
/// `inv.agda.libraries` the way `addDefaultLibraries` does.
///
/// Returns `Err(reason)` when the invocation cannot be served faithfully —
/// an unresolvable library or an unreadable `.agda-lib`.  The caller reports
/// that as an unsupported invocation rather than checking the file under a
/// guess.  A `flags:` field is **not** an error here any more; see
/// [`library_options`] and the module docs.
///
/// # Idempotence
///
/// Upstream runs this once per `setCommandLineOptions'` whose
/// `optAbsoluteIncludePaths` is still empty; a second call with the paths
/// already resolved does nothing.  Here the guard is the caller's: it is
/// called exactly once per *freshly parsed* [`Invocation`], which is once in
/// `main::run` and once per `Cmd_load` that carries its own `argv`.  Calling
/// it twice on the same value would prepend the same paths twice, which is
/// harmless for resolution but is not what upstream does, so do not.
pub fn set_library_paths(inv: &mut Invocation) -> Result<(), String> {
    let cwd = std::env::current_dir()
        .map_err(|e| format!("the working directory could not be read: {e}"))?;
    set_library_paths_at(&cwd, inv)
}

/// [`set_library_paths`] with the base directory given explicitly.
///
/// # Deviation from the Haskell original
///
/// Upstream has two roots, not one.  `setCommandLineOptions` (the batch run)
/// uses the **working directory**; `cmd_load'` (an editor load) re-runs
/// `setCommandLineOptions' root` with
/// `root = projectRoot fp (Imp.srcModuleName src)`, the **loaded file's own
/// project root**, which it can compute because it has already parsed the
/// file and knows how many components its module name has.
///
/// Both callers here pass the working directory, because the loader resolves
/// options *before* the file is parsed and so has no module name to count.
/// The two agree whenever the session was started in the project it is
/// editing, which is every case in `test/interaction` (the harness `cd`s into
/// the corpus directory) and the normal way an editor starts `agda`.  They
/// disagree for a session started in some *other* project, where this port
/// would consult the starting project's `.agda-lib` rather than the loaded
/// file's — over-resolution, not under-resolution, so it is named here rather
/// than left implicit.  Closing it needs the module name, i.e. a loader that
/// parses before it resolves options, which is a change to
/// `crate::pipeline::run`'s shape rather than to this module.
pub fn set_library_paths_at(cwd: &Path, inv: &mut Invocation) -> Result<(), String> {
    // Both halves of `setLibraryPaths` test `optUseLibs` first.
    if !inv.agda.use_libs {
        return Ok(());
    }
    let cwd = cwd.to_path_buf();
    with_lib_cache(|cache| set_library_paths_with(&cwd, inv, cache))
}

/// [`set_library_paths_at`], given the load's library cache.
fn set_library_paths_with(cwd: &Path, inv: &mut Invocation, cache: &mut LibCache) -> Result<(), String> {
    // `addDefaultLibraries root o`.
    if inv.agda.libraries.is_empty() {
        let (libs, incs, warnings) = get_default_libraries(cwd, inv.agda.default_libs, cache)
            .map_err(|e| render(&e))?;
        note_library_warnings(&warnings);
        prepend(&mut inv.agda.include_paths, incs);
        inv.agda.libraries = libs.iter().map(lib_name_to_string).collect();
    }

    // `setLibraryIncludes o`.
    let override_file: Option<&Path> = inv.agda.override_libraries_file.as_deref();
    let (installed, warnings) =
        get_installed_libraries(override_file, cache).map_err(|e| render(&e))?;
    note_library_warnings(&warnings);
    let names: Vec<LibName> = inv
        .agda
        .libraries
        .iter()
        .map(|s| agda_driver::interaction::library::base::parse_lib_name(s))
        .collect();
    let paths =
        library_include_paths(override_file, &installed, &names).map_err(|e| render(&e))?;
    prepend(&mut inv.agda.include_paths, paths);
    // A `flags:` on one of `installed` is deliberately *not* consulted here.
    // `libraryIncludePaths` contributes include paths only; a `depend:`ed
    // library's flags apply to that library's own files, which get them from
    // [`library_options`] when the cone reaches them, and to nothing else.
    // Measured — see the module docs.
    Ok(())
}

/// `getLibraryOptions f m`, minus the top-level module name:
/// `map _libPragmas <$> getAgdaLibFilesWithoutTopLevelModuleName f`.
///
/// ```haskell
/// getAgdaLibFilesWithoutTopLevelModuleName f = do
///   useLibs <- optUseLibs <$> commandLineOptions
///   if | useLibs   -> libToTCM $ getAgdaLibFile root
///      | otherwise -> return []
///   where root = takeDirectory $ filePath f
///
/// getLibraryOptions f m = map _libPragmas <$> getAgdaLibFiles f m
/// ```
///
/// `file` is the source file being checked — **not** the working directory,
/// and not the importing module's file.  `cwd` only makes a relative `file`
/// absolute.
///
/// The result is in the order upstream applies it, which is the order
/// `getAgdaLibFile` returns (at most one entry today, since
/// `findProjectConfig` yields at most one `.agda-lib` per directory).
/// Pragmas with no words are dropped: upstream would apply them and they are
/// the identity, and `test/interaction/Issue5250/Issue5250.agda-lib` is a
/// real `flags:` with an empty value.
///
/// `getAgdaLibFiles` also runs `checkLibraryFileNotTooFarDown`, which needs
/// the file's top-level module name.  That half is
/// [`library_too_far_down`], called next to this function by both callers
/// (`crate::pipeline` for the file on the command line, `crate::imports`
/// for an imported module).
pub fn library_options(
    use_libs: bool,
    cwd: &Path,
    file: &Path,
    cache: &mut LibCache,
) -> Result<Vec<OptionsPragma>, String> {
    if !use_libs {
        return Ok(Vec::new());
    }
    // `root = takeDirectory $ filePath f`.
    let Some(root) = absolute_parent(cwd, file) else {
        return Ok(Vec::new());
    };
    // Upstream reads a file's libraries from inside `Imp.parseSource`, i.e.
    // *after* the file has been read, so a path that does not exist never
    // reaches `getAgdaLibFile` and never produces a library error — it
    // produces `Cannot read file`, which is what
    // `exit_codes::a_missing_file_is_an_agda_diagnostic` pins.  A directory
    // that is not there has no `.agda-lib` in it anyway.
    if !root.is_dir() {
        return Ok(Vec::new());
    }
    let (libs, warnings) = get_agda_lib_file(&root, cache).map_err(|e| render(&e))?;
    note_library_warnings_at(&warnings, Some(&cwd.join(file)));
    Ok(libs
        .into_iter()
        .map(|l| l.pragmas)
        .filter(|p| !p.strings.is_empty())
        .collect())
}

/// `mapM_ (checkLibraryFileNotTooFarDown m) ls`, the half of
/// `getAgdaLibFiles f m` (`TypeChecking/Monad/Options.hs:146-150`) that
/// [`library_options`] leaves out because it needs the top-level module name:
///
/// ```haskell
/// checkLibraryFileNotTooFarDown m lib =
///   when (lib ^. libAbove < size m - 1) $ typeError $ LibTooFarDown m lib
/// ```
///
/// `name_size` is `size m`, the number of components of the file's top-level
/// module name (1 for `module _`, whose name is the file's root name).  A
/// library file for `A.B.C` in `dir/A/B` has to sit at least two directories
/// above the file, not in `dir/A` or `dir/A/B`.  The answer is the directory
/// of the first library file that is too far down (`takeDirectory (lib ^.
/// libFile)`, what `LibTooFarDown` prints), or `None` if there is none.  It is
/// `None` when `use_libs` is off, because `getAgdaLibFilesWithoutTopLevelModuleName`
/// returns `[]` then.
pub fn library_too_far_down(
    use_libs: bool,
    cwd: &Path,
    file: &Path,
    name_size: usize,
    cache: &mut LibCache,
) -> Result<Option<PathBuf>, String> {
    if !use_libs {
        return Ok(None);
    }
    let Some(root) = absolute_parent(cwd, file) else {
        return Ok(None);
    };
    if !root.is_dir() {
        return Ok(None);
    }
    let (libs, warnings) = get_agda_lib_file(&root, cache).map_err(|e| render(&e))?;
    note_library_warnings_at(&warnings, Some(&cwd.join(file)));
    // `lib ^. libAbove < size m - 1`, with `size m >= 1`.
    let limit = name_size.saturating_sub(1);
    Ok(libs.into_iter().find(|l| (l.above as usize) < limit).map(|l| {
        let f = if l.file.is_absolute() { l.file } else { root.join(l.file) };
        f.parent().map(Path::to_path_buf).unwrap_or(f)
    }))
}

/// A digest of what [`library_options`] returned, for the interface's
/// staleness record.
///
/// # Why this exists
///
/// `crate::iface`'s cone record is `(module name, hash of its source text)`
/// per module, and `cone_is_current` re-reads and re-hashes each module's
/// source.  A cone module's own `{-# OPTIONS #-}` is *inside* that source, so
/// editing it invalidates the interface; its library's `flags:` is not in any
/// file that record hashes, so editing **that** did not.  The window is
/// cross-project — a file in project `A` importing a module from project `B`,
/// with `B`'s `.agda-lib` edited and no source touched — and it is a wrong
/// "fresh", which is this project's one unacceptable outcome.  So the cone
/// record stores `combine_word(hash_text(source), library_flags_digest(…))`
/// and both sides compute it with *this* function, which is what makes them
/// agree by construction rather than by assertion.
///
/// A file's *own* library needs no such treatment: its flags are folded into
/// the invocation by `crate::pipeline::file_options` before
/// `crate::iface::fingerprint` is taken, so they are already in the option
/// fingerprint.
///
/// `0` for "no library contributed anything", so that the overwhelmingly
/// common case is a fixed constant rather than a hash of nothing.
#[must_use]
pub fn library_flags_digest(pragmas: &[OptionsPragma]) -> u64 {
    if pragmas.is_empty() {
        return 0;
    }
    let mut h: u64 = 1;
    for p in pragmas {
        for w in &p.strings {
            h = agda_utils::hash::combine_word(h, agda_utils::hash::hash_string(w));
        }
        // A separator, so that `flags: --a --b` in one field and `--a` plus
        // `--b` in two libraries are not the same digest.
        h = agda_utils::hash::combine_word(h, 1);
    }
    h
}

/// [`library_flags_digest`] of the library governing `file`, for a caller that
/// has no `Vec<OptionsPragma>` in hand.
///
/// An error reading the library becomes a digest that no successful read can
/// produce, so the interface is refused rather than believed.  That is the
/// conservative direction: a wrong "stale" is only slow.
#[must_use]
pub fn library_flags_digest_of(
    use_libs: bool,
    cwd: &Path,
    file: &Path,
    cache: &mut LibCache,
) -> u64 {
    match library_options(use_libs, cwd, file, cache) {
        Ok(ps) => library_flags_digest(&ps),
        Err(e) => agda_utils::hash::combine_word(
            agda_utils::hash::hash_string(&e),
            u64::from(u32::MAX),
        ),
    }
}

/// `incs ++ optIncludePaths o`: the library paths go *in front of* the ones
/// the command line asked for.
fn prepend(paths: &mut Vec<PathBuf>, front: Vec<PathBuf>) {
    if front.is_empty() {
        return;
    }
    let mut all = front;
    all.append(paths);
    *paths = all;
}

/// The directory a path lives in, made absolute against `cwd`.
fn absolute_parent(cwd: &Path, p: &Path) -> Option<PathBuf> {
    let parent = match p.parent().filter(|d| !d.as_os_str().is_empty()) {
        Some(d) => d.to_path_buf(),
        None => PathBuf::from("."),
    };
    Some(if parent.is_absolute() {
        parent
    } else {
        cwd.join(parent)
    })
}

/// A `LibName` back in the spelling `--library` uses.
///
/// Not injective, exactly as `parseLibName` is not: `foo-01` parses to the
/// same `LibName` as `foo-1` and comes back as the latter.  It is only used
/// to carry the project's `depends:` through `optLibraries` to
/// `libraryIncludePaths`, which re-parses it, and `parse_lib_name` of this
/// spelling is the same `LibName` again — which is the property the round
/// trip needs and the test below checks.
fn lib_name_to_string(n: &LibName) -> String {
    if n.version.is_empty() {
        n.base.clone()
    } else {
        let v: Vec<String> = n.version.iter().map(|d| d.to_string()).collect();
        format!("{}-{}", n.base, v.join("."))
    }
}

/// `formatLibError` over the whole error list, joined for a one-string
/// caller.  Upstream raises `typeError $ LibraryError errs`; this port has no
/// rendering for that `TypeError`, so the text is reported as an unsupported
/// invocation instead — which over-refuses, never under-refuses.
fn render(e: &agda_driver::interaction::library::base::LibErrors) -> String {
    e.errors
        .iter()
        .map(|err| {
            agda_driver::interaction::library::base::format_lib_error(
                &e.installed_libraries,
                err,
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A temporary directory this test owns, removed on drop.
    struct Dir(PathBuf);
    impl Drop for Dir {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).ok();
        }
    }
    fn tmp(tag: &str) -> Dir {
        let p = std::env::temp_dir().join(format!(
            "ragda-lib-wiring-{tag}-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::remove_dir_all(&p).ok();
        std::fs::create_dir_all(&p).unwrap();
        Dir(p)
    }

    fn inv(args: &[&str]) -> Invocation {
        let args: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        crate::options::parse(crate::PROGRAM_NAME, &args).expect("the fixtures parse")
    }

    #[test]
    fn no_libraries_switches_the_whole_thing_off() {
        let mut i = inv(&["--no-libraries", "-i/a"]);
        assert!(!i.agda.use_libs);
        set_library_paths(&mut i).unwrap();
        assert_eq!(i.agda.include_paths, vec![PathBuf::from("/a")]);
    }

    #[test]
    fn a_library_include_goes_in_front_of_the_command_line_ones() {
        let mut paths = vec![PathBuf::from("/cmdline")];
        prepend(&mut paths, vec![PathBuf::from("/lib"), PathBuf::from("/lib/src")]);
        assert_eq!(
            paths,
            vec![
                PathBuf::from("/lib"),
                PathBuf::from("/lib/src"),
                PathBuf::from("/cmdline")
            ]
        );
    }

    /// The load's cache is one cache: a second reader sees what the first
    /// found, without looking again.  And it is the *load's*: once its
    /// [`LibCacheScope`] is dropped, the next load reads the directory anew.
    #[test]
    fn the_library_cache_is_shared_within_a_load_and_dropped_after_it() {
        let d = tmp("shared-cache");
        let file = d.0.join("M.agda");
        std::fs::write(&file, "module M where\n").unwrap();
        let read = || with_lib_cache(|c| library_options(true, &d.0, &file, c)).unwrap();
        {
            let _load = LibCacheScope;
            assert!(read().is_empty(), "no library yet");
            std::fs::write(d.0.join("p.agda-lib"), "name: p\nflags: --safe\n").unwrap();
            // Still the first answer: the directory is not listed twice.
            assert!(read().is_empty(), "the second read listed the directory again");
        }
        assert_eq!(read().len(), 1, "a new load must see the new library");
    }

    #[test]
    fn a_flags_field_reaches_a_file_under_the_project_root() {
        let d = tmp("flags");
        std::fs::write(
            d.0.join("p.agda-lib"),
            "name: p\ninclude: src\nflags: --safe --cubical\n",
        )
        .unwrap();
        std::fs::create_dir_all(d.0.join("src")).unwrap();
        std::fs::write(d.0.join("src").join("M.agda"), "module M where\n").unwrap();
        let mut cache = LibCache::new();
        let ps = library_options(true, &d.0, &d.0.join("src").join("M.agda"), &mut cache).unwrap();
        assert_eq!(ps.len(), 1, "one project library");
        assert_eq!(ps[0].strings, vec!["--safe".to_owned(), "--cubical".to_owned()]);
    }

    /// The `include:` field has nothing to do with it:
    /// `getAgdaLibFilesWithoutTopLevelModuleName` walks *up* from the file's
    /// directory.  Measured against `agda` 2.9.0 — see the module docs.
    #[test]
    fn a_file_inside_the_project_but_outside_every_include_root_still_gets_the_flags() {
        let d = tmp("outside-include");
        std::fs::write(
            d.0.join("p.agda-lib"),
            "name: p\ninclude: src\nflags: --safe\n",
        )
        .unwrap();
        std::fs::create_dir_all(d.0.join("outside")).unwrap();
        std::fs::write(d.0.join("outside").join("O.agda"), "module O where\n").unwrap();
        let mut cache = LibCache::new();
        let ps =
            library_options(true, &d.0, &d.0.join("outside").join("O.agda"), &mut cache).unwrap();
        assert_eq!(ps.len(), 1);
        assert_eq!(ps[0].strings, vec!["--safe".to_owned()]);
    }

    /// The other half of that: a file with no `.agda-lib` at or above its
    /// directory picks up nothing.
    #[test]
    fn a_file_outside_every_project_gets_no_flags() {
        let d = tmp("no-project");
        std::fs::create_dir_all(d.0.join("q")).unwrap();
        std::fs::write(d.0.join("q").join("N.agda"), "module N where\n").unwrap();
        let mut cache = LibCache::new();
        let ps = library_options(true, &d.0, &d.0.join("q").join("N.agda"), &mut cache).unwrap();
        assert!(ps.is_empty(), "{ps:?}");
    }

    /// `--no-libraries` is the flag that switches the whole thing off, and it
    /// is tested first in `getAgdaLibFilesWithoutTopLevelModuleName` too.
    #[test]
    fn no_libraries_suppresses_the_flags_as_well_as_the_includes() {
        let d = tmp("nolibs-flags");
        std::fs::write(d.0.join("p.agda-lib"), "name: p\ninclude: .\nflags: --safe\n").unwrap();
        std::fs::write(d.0.join("M.agda"), "module M where\n").unwrap();
        let mut cache = LibCache::new();
        let ps = library_options(false, &d.0, &d.0.join("M.agda"), &mut cache).unwrap();
        assert!(ps.is_empty(), "{ps:?}");
    }

    /// `test/interaction/Issue5250/Issue5250.agda-lib` is literally `flags:`
    /// with nothing after it.  An empty pragma is the identity, and carrying
    /// it would make `crate::pragma::read`'s `count` non-zero for a library
    /// that asked for nothing.
    #[test]
    fn an_empty_flags_field_contributes_no_pragma() {
        let d = tmp("emptyflags");
        std::fs::write(d.0.join("p.agda-lib"), "flags:\ninclude: .\n").unwrap();
        std::fs::write(d.0.join("M.agda"), "module M where\n").unwrap();
        let mut cache = LibCache::new();
        let ps = library_options(true, &d.0, &d.0.join("M.agda"), &mut cache).unwrap();
        assert!(ps.is_empty(), "{ps:?}");
    }

    #[test]
    fn a_library_without_flags_is_accepted() {
        let d = tmp("noflags");
        std::fs::write(d.0.join("p.agda-lib"), "name: p\ninclude: . src\n").unwrap();
        let mut cache = LibCache::new();
        let (libs, _) = get_agda_lib_file(&d.0, &mut cache).unwrap();
        assert_eq!(libs.len(), 1);
        assert!(libs[0].pragmas.strings.is_empty());
        // The include paths are absolute, resolved against the `.agda-lib`'s
        // own directory — the property `BeforeSpaces` depends on.
        assert!(libs[0].includes.iter().all(|p| p.is_absolute()));
    }

    /// The whole invocation used to be refused when the *working directory's*
    /// project carried a `flags:`.  Upstream never applies that field from
    /// this path, so it must not stop the run any more.
    #[test]
    fn a_flags_field_no_longer_refuses_set_library_paths() {
        let d = tmp("nolonger");
        std::fs::write(
            d.0.join("p.agda-lib"),
            "name: p\ninclude: .\nflags: --safe --cubical\n",
        )
        .unwrap();
        let mut i = inv(&["--no-default-libraries", "-i/a"]);
        set_library_paths_at(&d.0, &mut i).expect("a flags: field is not an error here");
        assert!(
            i.agda.include_paths.iter().any(|p| *p == d.0),
            "the include: is still honoured: {:?}",
            i.agda.include_paths
        );
    }

    #[test]
    fn lib_names_round_trip_through_the_option_spelling() {
        use agda_driver::interaction::library::base::parse_lib_name;
        for s in ["foo", "foo-1.2", "standard-library-2.0"] {
            assert_eq!(lib_name_to_string(&parse_lib_name(s)), s);
        }
    }

    #[test]
    fn an_empty_prepend_leaves_the_list_alone() {
        let mut paths = vec![PathBuf::from("/a"), PathBuf::from("/b")];
        prepend(&mut paths, Vec::new());
        assert_eq!(paths, vec![PathBuf::from("/a"), PathBuf::from("/b")]);
    }
}
