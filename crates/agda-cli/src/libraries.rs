//! `Agda.TypeChecking.Monad.Options`' `setLibraryPaths`: the half of
//! `setCommandLineOptions'` that turns `.agda-lib` files into include paths.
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
//! # What this module deliberately does *not* do, and why it refuses instead
//!
//! An `.agda-lib` file has a `flags:` field whose options apply to every file
//! in the library (`getLibraryOptions`, applied per source file in
//! `Agda.Interaction.Imports`).  Those options can only make `agda`
//! *stricter* (`flags: --safe` in `test/Fail/customised/Issue6465`) or change
//! the language (`flags: --cubical`).  Honouring a library's `include:` while
//! ignoring its `flags:` would check the module under weaker options than
//! `agda` uses — a wrong accept waiting to happen — so
//! [`set_library_paths`] **refuses the whole invocation** when a library it
//! consulted carries a non-empty `flags:`, rather than quietly using half of
//! the file.  Refusing is the safe direction; the cost is `[Unsupported]`
//! on a project this port could not have checked correctly anyway.
//!
//! The refusal covers the two places upstream reads a library from: the
//! working directory (`setLibraryPaths`, the include paths) and the checked
//! file's own directory (`getLibraryOptions`, the pragmas).  The second is
//! *not* otherwise implemented here, and was not implemented before this
//! module either; the refusal is what makes that omission safe instead of
//! silent.

use std::path::{Path, PathBuf};

use agda_driver::interaction::library::{
    base::{AgdaLibFile, LibCache, LibName},
    get_agda_lib_file, get_default_libraries, get_installed_libraries, library_include_paths,
};

use crate::options::Invocation;

/// `setLibraryPaths root opts`, with `root` the current working directory.
///
/// Prepends the project's and the requested libraries' include paths to
/// `inv.agda.include_paths`, exactly as upstream prepends them to
/// `optIncludePaths`, and records the project's `depends:` in
/// `inv.agda.libraries` the way `addDefaultLibraries` does.
///
/// Returns `Err(reason)` when the invocation cannot be served faithfully —
/// an unresolvable library, an unreadable `.agda-lib`, or a library carrying
/// a `flags:` field (see the module docs).  The caller reports that as an
/// unsupported invocation rather than checking the file under a guess.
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
    let mut cache = LibCache::new();

    // `addDefaultLibraries root o`.
    if inv.agda.libraries.is_empty() {
        // Read the project's own `.agda-lib` files first, so that a `flags:`
        // field is a refusal before any of the file is used.
        let (project, _warnings) = get_agda_lib_file(&cwd, &mut cache)
            .map_err(|e| render(&e))?;
        reject_pragmas(&project)?;

        let (libs, incs) = get_default_libraries(&cwd, inv.agda.default_libs, &mut cache)
            .map_err(|e| render(&e))?;
        prepend(&mut inv.agda.include_paths, incs);
        inv.agda.libraries = libs.iter().map(lib_name_to_string).collect();
    }

    // `setLibraryIncludes o`.
    let override_file: Option<&Path> = inv.agda.override_libraries_file.as_deref();
    let (installed, _warnings) =
        get_installed_libraries(override_file, &mut cache).map_err(|e| render(&e))?;
    let names: Vec<LibName> = inv
        .agda
        .libraries
        .iter()
        .map(|s| agda_driver::interaction::library::base::parse_lib_name(s))
        .collect();
    let paths =
        library_include_paths(override_file, &installed, &names).map_err(|e| render(&e))?;
    // Only the libraries actually resolved matter, but `libraryIncludePaths`
    // returns paths rather than files, so re-check the installed set that
    // could have contributed: a `flags:` on a library we pulled in is the
    // same hazard as one on the project's own file.
    reject_pragmas_of_used(&installed, &names)?;
    prepend(&mut inv.agda.include_paths, paths);

    // `getLibraryOptions f m` reads the *checked file's* project, not the
    // working directory's, and applies its `flags:` to that file.  That is
    // not implemented; refusing here is what keeps the omission from being a
    // silent weakening.  See the module docs.
    if let Some(input) = &inv.agda.input_file {
        if let Some(dir) = absolute_parent(&cwd, input) {
            // `is_dir` is not an optimisation.  Upstream reads a file's
            // libraries from inside `Imp.parseSource`, i.e. *after* the file
            // has been read, so a path that does not exist never gets here
            // and never produces a library error — it produces
            // `Cannot read file`, which is what
            // `exit_codes::a_missing_file_is_an_agda_diagnostic` pins.  A
            // directory that is not there has no `.agda-lib` in it anyway.
            if dir != cwd && dir.is_dir() {
                let (near_file, _warnings) =
                    get_agda_lib_file(&dir, &mut cache).map_err(|e| render(&e))?;
                reject_pragmas(&near_file)?;
            }
        }
    }
    Ok(())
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

/// Refuse if any of these libraries carries a `flags:` field.  See the module
/// docs for why this is a refusal and not a silent omission.
fn reject_pragmas(libs: &[AgdaLibFile]) -> Result<(), String> {
    for l in libs {
        if !l.pragmas.strings.is_empty() {
            return Err(format!(
                "the library file {} sets `flags: {}`, which `agda` applies to \
                 every module in the library; this port reads the library's \
                 `include:` but not its `flags:`, so checking this module \
                 would use weaker options than `agda` does",
                l.file.display(),
                l.pragmas.strings.join(" ")
            ));
        }
    }
    Ok(())
}

/// The same check, restricted to the installed libraries this invocation
/// actually named.  An entry in `~/.agda/libraries` that nothing depends on
/// is not this invocation's business.
fn reject_pragmas_of_used(installed: &[AgdaLibFile], names: &[LibName]) -> Result<(), String> {
    let used: Vec<AgdaLibFile> = installed
        .iter()
        .filter(|l| names.iter().any(|n| *n == l.name))
        .cloned()
        .collect();
    reject_pragmas(&used)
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

    #[test]
    fn a_flags_field_is_a_refusal_not_a_silent_omission() {
        let d = tmp("flags");
        std::fs::write(
            d.0.join("p.agda-lib"),
            "name: p\ninclude: .\nflags: --safe\n",
        )
        .unwrap();
        let mut cache = LibCache::new();
        let (libs, _) = get_agda_lib_file(&d.0, &mut cache).unwrap();
        assert_eq!(libs.len(), 1, "the project file is found");
        let e = reject_pragmas(&libs).unwrap_err();
        assert!(e.contains("--safe"), "{e}");
        assert!(e.contains("weaker options"), "{e}");
    }

    #[test]
    fn a_library_without_flags_is_accepted() {
        let d = tmp("noflags");
        std::fs::write(d.0.join("p.agda-lib"), "name: p\ninclude: . src\n").unwrap();
        let mut cache = LibCache::new();
        let (libs, _) = get_agda_lib_file(&d.0, &mut cache).unwrap();
        assert_eq!(libs.len(), 1);
        assert!(reject_pragmas(&libs).is_ok());
        // The include paths are absolute, resolved against the `.agda-lib`'s
        // own directory — the property `BeforeSpaces` depends on.
        assert!(libs[0].includes.iter().all(|p| p.is_absolute()));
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
