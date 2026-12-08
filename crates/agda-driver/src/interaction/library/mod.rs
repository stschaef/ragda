//! Mirrors `Agda.Interaction.Library`: library management -- resolving
//! library names to `.agda-lib` files and include paths, locating a
//! project's root, and finding Agda's configuration directory.
//!
//! Sample use, as upstream's module doc shows it:
//!
//! ```text
//! // Get libraries as listed in the `.agda/libraries` file.
//! let (libs, warns) = get_installed_libraries(None, &mut cache)?;
//!
//! // Get the libraries (and immediate include paths) relevant for `project_root`.
//! // This involves locating and processing the .agda-lib file for the project.
//! let (lib_names, include_paths, lib_warns) = get_default_libraries(&project_root, true, &mut cache)?;
//!
//! // Get include paths of depended-on libraries.
//! let resolved_paths = library_include_paths(None, &libs, &lib_names)?;
//!
//! let all_paths = [include_paths, resolved_paths].concat();
//! ```
//!
//! # Deviation from the Haskell original
//!
//! * The `LibM`/`LibErrorIO` monad stack is not ported as a monad; see
//!   `base`'s module doc for how its three effects map onto plain Rust.  In
//!   particular, every function that upstream threads through
//!   `StateT LibState IO` takes an explicit `&mut LibCache` here.
//! * `Agda.Utils.Environment.expandEnvironmentVariables` and
//!   `Agda.Setup.getAgdaAppDir` (a different module each, upstream) are both
//!   ported into this file, next to their only callers here
//!   ([`get_libraries_file`] and friends), rather than into a separate
//!   `agda_utils::environment`/`agda_setup` module that does not exist yet.
//! * `getPrimitiveLibDir` (which needs `Agda.Setup.getDataFileName`, the
//!   installed-data-directory lookup for the bundled `lib/prim` tree) is
//!   *not* ported: it depends on this port's own installation/packaging
//!   story, which does not exist yet and is out of scope for file/library
//!   *resolution*.  [`classify_builtin_module`] takes the primitive lib dir
//!   as a parameter instead of looking it up itself, so it can still be
//!   ported and tested.

pub mod base;
pub mod parse;

use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use agda_utils::{AbsolutePath, List1};

use base::{
    find_lib_by, lib_name_for_current_dir, AgdaLibFile, AtLeastTwo, ExeMap, ExecutablesFile, LibCache,
    LibError, LibErrorKind, LibErrors, LibName, LibPositionInfo, LibrariesFile, LibWarning, LineNumber,
    ProjectConfig,
};

/// This port's Agda version, used to build the version-specific
/// `libraries-X`, `defaults-X`, `executables-X` file names.
///
/// # Deviation from the Haskell original
///
/// Upstream reads this from the cabal-generated `Paths_Agda` module
/// (`Agda.Version.version`).  `agda-cli::main::AGDA_VERSION` already carries
/// this same string for a different purpose (the `--version` banner), but
/// `agda-cli` is not (and, given the module graph, cannot be) a dependency
/// of `agda-driver`.  Keep the two in sync by hand until there is a shared
/// `agda-version` crate to hang this on.
pub const AGDA_VERSION: &str = "2.9.0";

/// `defaultLibraryFiles`: the `libraries` file names tried, in order --
/// version-specific first, falling back to the bare name.
pub fn default_library_files() -> List1<String> {
    List1::cons(format!("libraries-{AGDA_VERSION}"), vec!["libraries".to_string()])
}

/// `defaultsFiles`.
pub fn default_defaults_files() -> List1<String> {
    List1::cons(format!("defaults-{AGDA_VERSION}"), vec!["defaults".to_string()])
}

/// `defaultExecutableFiles`.
pub fn default_executable_files() -> List1<String> {
    List1::cons(format!("executables-{AGDA_VERSION}"), vec!["executables".to_string()])
}

/* -------------------------------------------------------------------------- */
/* Agda's configuration directory                                            */
/* -------------------------------------------------------------------------- */

/// `Agda.Setup.getAgdaAppDir`: the directory holding Agda's global
/// configuration (`libraries`, `defaults`, `executables`).  Overridable with
/// the `AGDA_DIR` environment variable.
///
/// # Search order (empirically determined)
///
/// Confirmed by running `agda --print-agda-app-dir` (2.9.0) with `AGDA_DIR`
/// unset, set to an existing directory, and set to a non-existing one:
///
/// 1. `$AGDA_DIR`, if set and that directory exists (canonicalized);
/// 2. if `$AGDA_DIR` is set but does *not* exist: print a warning to stderr
///    (`Warning: Environment variable AGDA_DIR points to non-existing
///    directory "...", using "..." instead.`, matched verbatim) and fall
///    through to the default;
/// 3. the legacy `~/.agda`, if that directory exists;
/// 4. otherwise the XDG config directory, `$XDG_CONFIG_HOME/agda` or
///    `~/.config/agda`.
pub fn get_agda_app_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("AGDA_DIR") {
        if Path::new(&dir).is_dir() {
            return std::fs::canonicalize(&dir).unwrap_or_else(|_| PathBuf::from(&dir));
        }
        let fallback = default_agda_dir();
        eprintln!(
            "Warning: Environment variable AGDA_DIR points to non-existing directory \"{dir}\", using \"{}\" instead.",
            fallback.display()
        );
        return fallback;
    }
    default_agda_dir()
}

fn default_agda_dir() -> PathBuf {
    if let Some(home) = home_dir() {
        let legacy = home.join(".agda");
        if legacy.is_dir() {
            return legacy;
        }
    }
    xdg_config_dir().join("agda")
}

fn home_dir() -> Option<PathBuf> {
    std::env::var_os("HOME").map(PathBuf::from)
}

fn xdg_config_dir() -> PathBuf {
    if let Some(dir) = std::env::var_os("XDG_CONFIG_HOME") {
        let p = PathBuf::from(dir);
        if p.is_absolute() {
            return p;
        }
    }
    home_dir().unwrap_or_default().join(".config")
}

/// `Agda.Utils.Environment.expandEnvironmentVariables` /
/// `expandVars`: expand `~/`, `$VAR` and `${VAR}` in a string.  `~` is
/// recognised as `$HOME` only at the very start of the string.
pub fn expand_environment_variables(s: &str) -> String {
    let home = home_dir().map(|p| p.to_string_lossy().into_owned()).unwrap_or_default();
    expand_vars(&home, s)
}

fn expand_vars(home: &str, s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    if chars.first() == Some(&'~') && chars.get(1) == Some(&'/') {
        out.push_str(home);
        out.push('/');
        i = 2;
    } else if chars.first() == Some(&'\\') && chars.get(1) == Some(&'~') {
        out.push('~');
        i = 2;
    }
    while i < chars.len() {
        match chars[i] {
            '$' if chars.get(i + 1) == Some(&'$') => {
                out.push('$');
                i += 2;
            }
            '$' if matches!(chars.get(i + 1), Some(c) if *c == '_' || c.is_alphabetic()) => {
                let mut j = i + 1;
                while j < chars.len() && (chars[j] == '_' || chars[j].is_alphanumeric()) {
                    j += 1;
                }
                let var: String = chars[i + 1..j].iter().collect();
                if let Ok(val) = std::env::var(&var) {
                    out.push_str(&val);
                }
                i = j;
            }
            '$' if chars.get(i + 1) == Some(&'{') => {
                if let Some(close) = chars[i + 2..].iter().position(|&c| c == '}') {
                    let var: String = chars[i + 2..i + 2 + close].iter().collect();
                    if let Ok(val) = std::env::var(&var) {
                        out.push_str(&val);
                    }
                    i = i + 2 + close + 1;
                } else {
                    // Unterminated '{': keep the rest literally, as upstream
                    // aborts tokenizing on this.
                    out.extend(&chars[i..]);
                    break;
                }
            }
            c => {
                out.push(c);
                i += 1;
            }
        }
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Finding a project's root                                                  */
/* -------------------------------------------------------------------------- */

/// `findProjectConfig`: find the `.agda-lib` file governing `root`, walking
/// up parent directories until one is found or the file-system root is
/// reached.
///
/// A permission error listing a directory's contents is treated as "no
/// `.agda-lib` file here", matching upstream's `handlePermissionException`
/// (issue #7331): it terminates the search with [`ProjectConfig::Default`]
/// rather than propagating the error.
pub fn find_project_config(root: &Path, cache: &mut LibCache) -> Result<ProjectConfig, LibErrors> {
    let canon = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    if let Some(conf) = cache.project_configs.get(&canon) {
        return Ok(conf.clone());
    }
    let entries = match std::fs::read_dir(root) {
        Ok(rd) => rd,
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => return Ok(ProjectConfig::Default),
        Err(e) => {
            return Err(LibErrors {
                installed_libraries: Vec::new(),
                errors: List1::singleton(LibError(
                    None,
                    LibErrorKind::ReadError(e.to_string(), "Failed to list directory.".to_string()),
                )),
            });
        }
    };
    let mut lib_files: Vec<String> = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if Path::new(&name).extension().is_some_and(|e| e == "agda-lib") && root.join(&name).is_file() {
            lib_files.push(name);
        }
    }
    // Upstream's directory listing order is OS-dependent and unspecified;
    // sorting here only affects which of several equally-valid orderings we
    // pick, not any observable classification (empty/one/many), so it is
    // safe and makes this deterministic.
    lib_files.sort();
    let conf = match lib_files.as_slice() {
        [] => match up_path(root) {
            Some(up) => {
                let parent = find_project_config(&up, cache)?;
                let conf = parent.map_above(|a| a + 1);
                cache.project_configs.insert(canon, conf.clone());
                conf
            }
            None => ProjectConfig::Default,
        },
        [file] => {
            let conf =
                ProjectConfig::Project { root: root.to_path_buf(), agda_lib_file: PathBuf::from(file), above: 0 };
            cache.project_configs.insert(canon, conf.clone());
            conf
        }
        [f1, f2, rest @ ..] => {
            return Err(LibErrors {
                installed_libraries: Vec::new(),
                errors: List1::singleton(LibError(
                    None,
                    LibErrorKind::SeveralAgdaLibFiles(
                        root.to_path_buf(),
                        AtLeastTwo::new(
                            PathBuf::from(f1),
                            PathBuf::from(f2),
                            rest.iter().map(PathBuf::from).collect(),
                        ),
                    ),
                )),
            });
        }
    };
    Ok(conf)
}

/// One directory up from `root`, or `None` at the file-system root (where
/// `root/..` canonicalizes back to `root` itself).
fn up_path(root: &Path) -> Option<PathBuf> {
    let up = std::fs::canonicalize(root.join("..")).ok()?;
    let canon_root = std::fs::canonicalize(root).ok()?;
    if up == canon_root {
        None
    } else {
        Some(up)
    }
}

/// `findProjectRoot`.
pub fn find_project_root(root: &Path, cache: &mut LibCache) -> Result<Option<PathBuf>, LibErrors> {
    Ok(match find_project_config(root, cache)? {
        ProjectConfig::Project { root, .. } => Some(root),
        ProjectConfig::Default => None,
    })
}

/// `getAgdaLibFile`: the content of the `.agda-lib` file governing `path`,
/// if any (there is at most one, per [`find_project_config`]).
pub fn get_agda_lib_file(
    path: &Path,
    cache: &mut LibCache,
) -> Result<(Vec<AgdaLibFile>, Vec<LibWarning>), LibErrors> {
    match find_project_config(path, cache)? {
        ProjectConfig::Default => Ok((Vec::new(), Vec::new())),
        ProjectConfig::Project { root, agda_lib_file, above } => {
            let (result, warnings) = parse_lib_files(None, &[(0, root.join(agda_lib_file))], cache);
            let libs = result.map_err(|errs| LibErrors { installed_libraries: Vec::new(), errors: errs })?;
            Ok((libs.into_iter().map(|mut l| { l.above = above; l }).collect(), warnings))
        }
    }
}

/// `getDefaultLibraries`: dependencies and include paths for a project root.
/// If the project has no `.agda-lib` file, falls back to the `defaults`
/// file (when `use_defaults`) and the current directory.
///
/// The warnings are those `LibM`'s writer collects reading the project's
/// `.agda-lib` (`libToTCM` raises them).
#[allow(clippy::type_complexity)]
pub fn get_default_libraries(
    root: &Path,
    use_defaults: bool,
    cache: &mut LibCache,
) -> Result<(Vec<LibName>, Vec<PathBuf>, Vec<LibWarning>), LibErrors> {
    let (libs, warnings) = get_agda_lib_file(root, cache)?;
    if libs.is_empty() {
        let names = if use_defaults {
            let (mut names, errs) = read_defaults_file();
            if let Some(errs1) = List1::from_vec(errs) {
                return Err(LibErrors { installed_libraries: Vec::new(), errors: errs1 });
            }
            names.insert(0, lib_name_for_current_dir());
            names
        } else {
            Vec::new()
        };
        Ok((names, Vec::new(), warnings))
    } else {
        let depends: Vec<LibName> = libs.iter().flat_map(|l| l.depends.clone()).collect();
        let mut includes = Vec::new();
        let mut seen = HashSet::new();
        for l in &libs {
            for inc in &l.includes {
                if seen.insert(inc.clone()) {
                    includes.push(inc.clone());
                }
            }
        }
        Ok((depends, includes, warnings))
    }
}

/// `readDefaultsFile`: the library names to use by default, from the first
/// existing `defaults`-family file under [`get_agda_app_dir`]; none if no
/// such file exists.
pub fn read_defaults_file() -> (Vec<LibName>, Vec<LibError>) {
    let agda_dir = get_agda_app_dir();
    let Some(file) = default_defaults_files().iter().map(|n| agda_dir.join(n)).find(|p| p.is_file()) else {
        return (Vec::new(), Vec::new());
    };
    match std::fs::read_to_string(&file) {
        Ok(contents) => {
            let names = strip_comment_lines(&contents)
                .into_iter()
                .flat_map(|(_, s)| parse::split_commas(&s))
                .map(|s| base::parse_lib_name(&s))
                .collect();
            (names, Vec::new())
        }
        Err(e) => (
            Vec::new(),
            vec![LibError(None, LibErrorKind::ReadError(e.to_string(), "Failed to read defaults file.".to_string()))],
        ),
    }
}

/* -------------------------------------------------------------------------- */
/* The installed libraries                                                   */
/* -------------------------------------------------------------------------- */

/// `getLibrariesFile`: the path of the `libraries` file, and whether it
/// exists.  A user-supplied override that does not exist is reported as
/// `Err` (its path), exactly as upstream's `throwError overrideLibFile`.
pub fn get_libraries_file(override_file: Option<&Path>) -> Result<LibrariesFile, PathBuf> {
    if let Some(f) = override_file {
        return if f.is_file() {
            Ok(LibrariesFile { path: f.to_path_buf(), exists: true })
        } else {
            Err(f.to_path_buf())
        };
    }
    let agda_dir = get_agda_app_dir();
    let candidates = default_library_files();
    for name in candidates.iter() {
        let p = agda_dir.join(name);
        if p.is_file() {
            return Ok(LibrariesFile { path: p, exists: true });
        }
    }
    Ok(LibrariesFile { path: agda_dir.join(candidates.last()), exists: false })
}

/// `stripCommentLines`: number the lines of a file, strip line comments and
/// trailing whitespace from each, and drop the ones that become empty.
pub fn strip_comment_lines(s: &str) -> Vec<(LineNumber, String)> {
    s.lines()
        .enumerate()
        .filter_map(|(i, line)| {
            let t = parse::trim_line_comment(line);
            if t.is_empty() {
                None
            } else {
                Some(((i + 1) as LineNumber, t))
            }
        })
        .collect()
}

/// `getInstalledLibraries`: the parsed content of every `.agda-lib` file
/// listed in the `libraries` file, plus any warnings.  Returns nothing (no
/// error) if the `libraries` file does not exist.
pub fn get_installed_libraries(
    override_file: Option<&Path>,
    cache: &mut LibCache,
) -> Result<(Vec<AgdaLibFile>, Vec<LibWarning>), LibErrors> {
    let file = get_libraries_file(override_file).map_err(|missing| LibErrors {
        installed_libraries: Vec::new(),
        errors: List1::singleton(LibError(None, LibErrorKind::LibrariesFileNotFound(missing))),
    })?;
    if !file.exists {
        return Ok((Vec::new(), Vec::new()));
    }
    let contents = std::fs::read_to_string(&file.path).map_err(|e| LibErrors {
        installed_libraries: Vec::new(),
        errors: List1::singleton(LibError(
            None,
            LibErrorKind::ReadError(e.to_string(), "Failed to read installed libraries.".to_string()),
        )),
    })?;
    let expanded: Vec<(LineNumber, PathBuf)> = strip_comment_lines(&contents)
        .into_iter()
        .map(|(ln, s)| (ln, PathBuf::from(expand_environment_variables(&s))))
        .collect();
    let mut seen = HashSet::new();
    let deduped: Vec<(LineNumber, PathBuf)> = expanded.into_iter().filter(|(_, p)| seen.insert(p.clone())).collect();
    let (result, warnings) = parse_lib_files(Some(&file), &deduped, cache);
    result
        .map(|libs| (libs, warnings))
        .map_err(|errs| LibErrors { installed_libraries: Vec::new(), errors: errs })
}

/// `parseLibFiles`: parse (and cache) a batch of `.agda-lib` files, paired
/// with their line number in a `libraries` file (`0` if not from one).
/// Returns the successfully parsed files, deduplicated by `file` path
/// (`nubOn _libFile`, first occurrence wins), plus warnings -- or every
/// parse error, if any file failed.
pub fn parse_lib_files(
    libraries_file: Option<&LibrariesFile>,
    files: &[(LineNumber, PathBuf)],
    cache: &mut LibCache,
) -> (Result<Vec<AgdaLibFile>, List1<LibError>>, Vec<LibWarning>) {
    let mut warnings = Vec::new();
    let mut oks: Vec<AgdaLibFile> = Vec::new();
    let mut errs: Vec<LibError> = Vec::new();
    for (ln, file) in files {
        let canon = std::fs::canonicalize(file).unwrap_or_else(|_| file.clone());
        if let Some(lib) = cache.agda_lib_files.get(&canon) {
            oks.push(lib.clone());
            continue;
        }
        let (res, ws) = parse::parse_lib_file(file);
        let pos = LibPositionInfo {
            lib_file_pos: libraries_file.map(|f| f.path.clone()),
            line_num_pos: *ln,
            file_pos: file.clone(),
        };
        for w in ws {
            warnings.push(LibWarning(Some(pos.clone()), w));
        }
        match res {
            Ok(lib) => {
                cache.agda_lib_files.insert(canon, lib.clone());
                oks.push(lib);
            }
            Err(e) => errs.push(LibError(Some(pos), LibErrorKind::LibParseError(e))),
        }
    }
    if let Some(errs1) = List1::from_vec(errs) {
        return (Err(errs1), warnings);
    }
    let mut seen = HashSet::new();
    let deduped: Vec<AgdaLibFile> = oks.into_iter().filter(|l| seen.insert(l.file.clone())).collect();
    (Ok(deduped), warnings)
}

/* -------------------------------------------------------------------------- */
/* Trusted executables                                                       */
/* -------------------------------------------------------------------------- */

#[cfg(windows)]
const EXE_EXTENSION: &str = "exe";
#[cfg(not(windows))]
const EXE_EXTENSION: &str = "";

/// `getExecutablesFile`.
pub fn get_executables_file() -> ExecutablesFile {
    let agda_dir = get_agda_app_dir();
    let candidates = default_executable_files();
    for name in candidates.iter() {
        let p = agda_dir.join(name);
        if p.is_file() {
            return ExecutablesFile { path: p, exists: true };
        }
    }
    ExecutablesFile { path: agda_dir.join(candidates.last()), exists: false }
}

/// `getTrustedExecutables`: the trusted executables Agda knows about; none
/// if the `executables` file does not exist.
pub fn get_trusted_executables() -> Result<(ExeMap, Vec<LibWarning>), LibErrors> {
    let file = get_executables_file();
    if !file.exists {
        return Ok((ExeMap::new(), Vec::new()));
    }
    let contents = std::fs::read_to_string(&file.path).map_err(|e| LibErrors {
        installed_libraries: Vec::new(),
        errors: List1::singleton(LibError(
            None,
            LibErrorKind::ReadError(e.to_string(), "Failed to read trusted executables.".to_string()),
        )),
    })?;
    let lines: Vec<(LineNumber, String)> = strip_comment_lines(&contents)
        .into_iter()
        .map(|(ln, s)| (ln, expand_environment_variables(&s)))
        .collect();
    parse_executables_file(&file, &lines).map(|m| (m, Vec::new()))
}

/// `parseExecutablesFile`.
fn parse_executables_file(file: &ExecutablesFile, lines: &[(LineNumber, String)]) -> Result<ExeMap, LibErrors> {
    let mut grouped: HashMap<String, Vec<(LineNumber, PathBuf)>> = HashMap::new();
    for (ln, fp) in lines {
        let path = Path::new(fp);
        let base_name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let name = if EXE_EXTENSION.is_empty() {
            base_name
        } else {
            base_name.strip_suffix(&format!(".{EXE_EXTENSION}")).map(str::to_string).unwrap_or(base_name)
        };
        let abs = std::fs::canonicalize(fp).unwrap_or_else(|_| PathBuf::from(fp));
        grouped.entry(name).or_default().push((*ln, abs));
    }
    let mut result = ExeMap::new();
    let mut dup_errors: Vec<LibError> = Vec::new();
    for (name, mut entries) in grouped {
        if entries.len() == 1 {
            result.insert(name, entries.pop().unwrap().1);
        } else {
            let mut it = entries.into_iter();
            let first = it.next().expect("len > 1");
            let second = it.next().expect("len > 1");
            let rest: Vec<_> = it.collect();
            dup_errors.push(LibError(
                None,
                LibErrorKind::DuplicateExecutable(file.path.clone(), name, AtLeastTwo::new(first, second, rest)),
            ));
        }
    }
    if let Some(errs) = List1::from_vec(dup_errors) {
        return Err(LibErrors { installed_libraries: Vec::new(), errors: errs });
    }
    Ok(result)
}

/* -------------------------------------------------------------------------- */
/* Resolving library names to include paths                                  */
/* -------------------------------------------------------------------------- */

/// `findLib`.
pub fn find_lib<'a>(x: &LibName, libs: &'a [AgdaLibFile]) -> Vec<&'a AgdaLibFile> {
    find_lib_by(|l| &l.name, x, libs)
}

/// `libraryIncludePaths`: every include path for a list of libraries to
/// use, following dependencies.  Contains `"."` if `names` does.
///
/// Dependency resolution is a work-list algorithm with an explicit
/// `visited` set (`find`, upstream): a library already visited is skipped
/// rather than reprocessed, which is what makes a dependency cycle
/// terminate (rather than diverge) without needing a separate cycle error --
/// upstream raises none for a cycle, and neither does this.
pub fn library_include_paths(
    override_file: Option<&Path>,
    libs: &[AgdaLibFile],
    names: &[LibName],
) -> Result<Vec<PathBuf>, LibErrors> {
    let file = get_libraries_file(override_file).map_err(|missing| LibErrors {
        installed_libraries: libs.to_vec(),
        errors: List1::singleton(LibError(None, LibErrorKind::LibrariesFileNotFound(missing))),
    })?;

    let (dots, real_names): (Vec<&LibName>, Vec<&LibName>) =
        names.iter().partition(|n| **n == lib_name_for_current_dir());

    let mut visited: Vec<LibName> = Vec::new();
    let mut resolved: Vec<AgdaLibFile> = Vec::new();
    let mut errors: Vec<LibError> = Vec::new();
    let work: VecDeque<LibName> = real_names.into_iter().cloned().collect();
    find_libs(&file, libs, &mut visited, work, &mut resolved, &mut errors);

    if let Some(errs1) = List1::from_vec(errors) {
        return Err(LibErrors { installed_libraries: libs.to_vec(), errors: errs1 });
    }

    let mut includes = Vec::new();
    if !dots.is_empty() {
        includes.push(PathBuf::from("."));
    }
    let mut seen = HashSet::new();
    for l in &resolved {
        for inc in &l.includes {
            if seen.insert(inc.clone()) {
                includes.push(inc.clone());
            }
        }
    }
    Ok(includes)
}

/// The `find` work list from `libraryIncludePaths`, as a loop over an
/// explicit deque so that a dependency's own dependencies are processed
/// *before* the sibling that follows it in the work list -- matching
/// upstream's `let xs' = foldMap _libDepends ml ++ xs` (depends-first, i.e.
/// depth-first) rather than a breadth-first "append to the end" order.
fn find_libs(
    file: &LibrariesFile,
    all_libs: &[AgdaLibFile],
    visited: &mut Vec<LibName>,
    mut work: VecDeque<LibName>,
    resolved: &mut Vec<AgdaLibFile>,
    errors: &mut Vec<LibError>,
) {
    while let Some(x) = work.pop_front() {
        if visited.contains(&x) {
            continue;
        }
        match find_lib(&x, all_libs).as_slice() {
            [] => errors.push(LibError(None, LibErrorKind::LibNotFound(file.clone(), x.clone()))),
            [one] => {
                for d in one.depends.iter().rev() {
                    work.push_front(d.clone());
                }
                resolved.push((*one).clone());
            }
            many => {
                let mut it = many.iter();
                let a = (*it.next().expect("len >= 2")).clone();
                let b = (*it.next().expect("len >= 2")).clone();
                let rest: Vec<AgdaLibFile> = it.map(|l| (*l).clone()).collect();
                errors.push(LibError(None, LibErrorKind::AmbiguousLib(x.clone(), AtLeastTwo::new(a, b, rest))));
            }
        }
        visited.push(x);
    }
}

/* -------------------------------------------------------------------------- */
/* Agda's builtin modules                                                    */
/* -------------------------------------------------------------------------- */

fn agda_builtin(parts: &[&str]) -> PathBuf {
    let mut p = PathBuf::from("Agda").join("Builtin");
    for part in parts {
        p.push(part);
    }
    p
}

/// `agdaPrimitive`.
pub fn agda_primitive() -> PathBuf {
    PathBuf::from("Agda").join("Primitive.agda")
}

/// `agdaPrimitiveCubical`.
pub fn agda_primitive_cubical() -> PathBuf {
    PathBuf::from("Agda").join("Primitive").join("Cubical.agda")
}

/// `primitiveModules`.
pub fn primitive_modules() -> HashSet<PathBuf> {
    [agda_primitive(), agda_primitive_cubical()].into_iter().collect()
}

/// `builtinModulesWithSafePostulates`.
pub fn builtin_modules_with_safe_postulates() -> HashSet<PathBuf> {
    let mut set = primitive_modules();
    for parts in [
        &["Bool.agda"][..],
        &["Char.agda"],
        &["Char", "Properties.agda"],
        &["Coinduction.agda"],
        &["Cubical", "Equiv.agda"],
        &["Cubical", "Glue.agda"],
        &["Cubical", "HCompU.agda"],
        &["Cubical", "Id.agda"],
        &["Cubical", "Path.agda"],
        &["Cubical", "Sub.agda"],
        &["Equality", "Erase.agda"],
        &["Equality.agda"],
        &["Erased", "Funext.agda"],
        &["Erased", "Propext.agda"],
        &["Erased", "Quotient.agda"],
        &["Float.agda"],
        &["Float", "Properties.agda"],
        &["FromNat.agda"],
        &["FromNeg.agda"],
        &["FromString.agda"],
        &["Int.agda"],
        &["IO.agda"],
        &["List.agda"],
        &["Maybe.agda"],
        &["Nat.agda"],
        &["Reflection.agda"],
        &["Reflection", "Properties.agda"],
        &["Reflection", "External.agda"],
        &["Sigma.agda"],
        &["Size.agda"],
        &["Strict.agda"],
        &["String.agda"],
        &["String", "Properties.agda"],
        &["Unit.agda"],
        &["Word.agda"],
        &["Word", "Properties.agda"],
    ] {
        set.insert(agda_builtin(parts));
    }
    set
}

/// `builtinModulesWithUnsafePostulates`.
pub fn builtin_modules_with_unsafe_postulates() -> HashSet<PathBuf> {
    [agda_builtin(&["TrustMe.agda"]), agda_builtin(&["Equality", "Rewrite.agda"])].into_iter().collect()
}

/// `builtinModules`.
pub fn builtin_modules() -> HashSet<PathBuf> {
    let mut set = builtin_modules_with_safe_postulates();
    set.extend(builtin_modules_with_unsafe_postulates());
    set
}

/// `IsBuiltinModule`.
///
/// # Deviation from the Haskell original
///
/// This canonically belongs to `Agda.TypeChecking.Monad.Base.Types`, not
/// yet ported; this is a local copy, following the same pattern
/// `agda-driver::interaction::options::types` already uses for `Cubical`
/// and friends (see that module's doc comment).  Delete this and repoint
/// callers once the real one exists.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IsBuiltinModule {
    IsAgdaPrimitive,
    IsAgdaPrimitiveCubical,
    IsBuiltinModuleWithSafePostulates,
    IsBuiltinModule,
}

/// `classifyBuiltinModule_`: is `fp` one of Agda's primitive modules, given
/// `prim_lib_dir` (the result of the un-ported `getPrimitiveLibDir`; see the
/// module doc)?
pub fn classify_builtin_module(prim_lib_dir: &AbsolutePath, fp: &AbsolutePath) -> Option<IsBuiltinModule> {
    let rel = fp.as_path().strip_prefix(prim_lib_dir.as_path()).ok()?.to_path_buf();
    if builtin_modules_with_unsafe_postulates().contains(&rel) {
        Some(IsBuiltinModule::IsBuiltinModule)
    } else if rel == agda_primitive() {
        Some(IsBuiltinModule::IsAgdaPrimitive)
    } else if rel == agda_primitive_cubical() {
        Some(IsBuiltinModule::IsAgdaPrimitiveCubical)
    } else if builtin_modules_with_safe_postulates().contains(&rel) {
        Some(IsBuiltinModule::IsBuiltinModuleWithSafePostulates)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A private `AGDA_DIR`, so tests never touch the real home directory.
    struct TempAgdaDir {
        path: PathBuf,
    }

    impl TempAgdaDir {
        fn new(tag: &str) -> TempAgdaDir {
            let path = std::env::temp_dir().join(format!(
                "ragda-library-test-{tag}-{}-{}",
                std::process::id(),
                std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
            ));
            std::fs::create_dir_all(&path).unwrap();
            TempAgdaDir { path }
        }
    }

    impl Drop for TempAgdaDir {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.path).ok();
        }
    }

    #[test]
    fn default_file_lists_are_version_first() {
        let files = default_library_files();
        assert_eq!(files.as_slice(), &[format!("libraries-{AGDA_VERSION}"), "libraries".to_string()]);
    }

    #[test]
    fn expand_environment_variables_examples() {
        // SAFETY-ish: tests run single-threaded per process by default for
        // `cargo test`, but to be safe we use a variable name unlikely to
        // collide with anything real.
        std::env::set_var("RAGDA_TEST_VAR_XYZ", "value");
        assert_eq!(expand_vars("/home/x", "$RAGDA_TEST_VAR_XYZ/lib"), "value/lib");
        assert_eq!(expand_vars("/home/x", "${RAGDA_TEST_VAR_XYZ}/lib"), "value/lib");
        assert_eq!(expand_vars("/home/x", "~/lib"), "/home/x/lib");
        // Only recognised at the very start.
        assert_eq!(expand_vars("/home/x", "a~/lib"), "a~/lib");
        assert_eq!(expand_vars("/home/x", "\\~/lib"), "~/lib");
        assert_eq!(expand_vars("/home/x", "$$lit"), "$lit");
        std::env::remove_var("RAGDA_TEST_VAR_XYZ");
    }

    #[test]
    fn find_project_config_walks_up_to_find_the_lib_file() {
        let tmp = TempAgdaDir::new("findcfg");
        let sub = tmp.path.join("a").join("b");
        std::fs::create_dir_all(&sub).unwrap();
        std::fs::write(tmp.path.join("root.agda-lib"), "name: Root\ninclude: .\n").unwrap();
        let mut cache = LibCache::new();
        let conf = find_project_config(&sub, &mut cache).unwrap();
        match conf {
            ProjectConfig::Project { root, agda_lib_file, above } => {
                assert_eq!(std::fs::canonicalize(root).unwrap(), std::fs::canonicalize(&tmp.path).unwrap());
                assert_eq!(agda_lib_file, PathBuf::from("root.agda-lib"));
                assert_eq!(above, 2);
            }
            ProjectConfig::Default => panic!("expected a project config"),
        }
    }

    #[test]
    fn find_project_config_defaults_when_nothing_found() {
        let tmp = TempAgdaDir::new("nodefault");
        let mut cache = LibCache::new();
        // /tmp/... has no .agda-lib anywhere above it in a test sandbox.
        let conf = find_project_config(&tmp.path, &mut cache).unwrap();
        assert!(matches!(conf, ProjectConfig::Default));
    }

    #[test]
    fn find_project_config_reports_several_lib_files() {
        let tmp = TempAgdaDir::new("several");
        std::fs::write(tmp.path.join("a.agda-lib"), "").unwrap();
        std::fs::write(tmp.path.join("b.agda-lib"), "").unwrap();
        let mut cache = LibCache::new();
        let err = find_project_config(&tmp.path, &mut cache).unwrap_err();
        match &err.errors.head().1 {
            LibErrorKind::SeveralAgdaLibFiles(root, files) => {
                assert_eq!(root, &tmp.path);
                assert_eq!(files.len(), 2);
            }
            other => panic!("expected SeveralAgdaLibFiles, got {other:?}"),
        }
    }

    #[test]
    fn get_agda_lib_file_reads_the_project_lib_file() {
        let tmp = TempAgdaDir::new("getlib");
        std::fs::write(tmp.path.join("x.agda-lib"), "name: Main\ninclude: .\ndepend: foo\n").unwrap();
        let mut cache = LibCache::new();
        let (libs, warnings) = get_agda_lib_file(&tmp.path, &mut cache).unwrap();
        assert!(warnings.is_empty());
        assert_eq!(libs.len(), 1);
        assert_eq!(libs[0].name, LibName::new("Main"));
        assert_eq!(libs[0].depends, vec![LibName::new("foo")]);
    }

    #[test]
    fn get_installed_libraries_reports_a_missing_override_file() {
        let missing = std::env::temp_dir().join("ragda-definitely-missing-libraries-file");
        let mut cache = LibCache::new();
        let err = get_installed_libraries(Some(&missing), &mut cache).unwrap_err();
        match &err.errors.head().1 {
            LibErrorKind::LibrariesFileNotFound(p) => assert_eq!(p, &missing),
            other => panic!("expected LibrariesFileNotFound, got {other:?}"),
        }
    }

    #[test]
    fn get_installed_libraries_parses_every_listed_lib_file() {
        let tmp = TempAgdaDir::new("installed");
        let lib_a_dir = tmp.path.join("a");
        std::fs::create_dir_all(&lib_a_dir).unwrap();
        std::fs::write(lib_a_dir.join("a.agda-lib"), "name: liba\ninclude: .\n").unwrap();
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, format!("{}\n", lib_a_dir.join("a.agda-lib").display())).unwrap();

        let mut cache = LibCache::new();
        let (libs, warnings) = get_installed_libraries(Some(&libraries_file), &mut cache).unwrap();
        assert!(warnings.is_empty());
        assert_eq!(libs.len(), 1);
        assert_eq!(libs[0].name, LibName::new("liba"));
    }

    #[test]
    fn library_include_paths_resolves_dependencies_and_dedupes_includes() {
        let a = AgdaLibFile {
            name: LibName::new("a"),
            file: PathBuf::from("/a.agda-lib"),
            above: 0,
            includes: vec![PathBuf::from("/a/src")],
            depends: vec![LibName::new("b")],
            pragmas: Default::default(),
        };
        let b = AgdaLibFile {
            name: LibName::new("b"),
            file: PathBuf::from("/b.agda-lib"),
            above: 0,
            includes: vec![PathBuf::from("/b/src"), PathBuf::from("/a/src")],
            depends: vec![],
            pragmas: Default::default(),
        };
        let libs = vec![a, b];
        let tmp = TempAgdaDir::new("incpaths");
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, "").unwrap();
        let paths = library_include_paths(Some(&libraries_file), &libs, std::slice::from_ref(&LibName::new("a")))
            .unwrap();
        assert_eq!(paths, vec![PathBuf::from("/a/src"), PathBuf::from("/b/src")]);
    }

    #[test]
    fn library_include_paths_handles_a_dependency_cycle_without_diverging() {
        // a depends on b, b depends on a: must terminate, and both resolve.
        let a = AgdaLibFile {
            name: LibName::new("a"),
            file: PathBuf::from("/a.agda-lib"),
            above: 0,
            includes: vec![PathBuf::from("/a/src")],
            depends: vec![LibName::new("b")],
            pragmas: Default::default(),
        };
        let b = AgdaLibFile {
            name: LibName::new("b"),
            file: PathBuf::from("/b.agda-lib"),
            above: 0,
            includes: vec![PathBuf::from("/b/src")],
            depends: vec![LibName::new("a")],
            pragmas: Default::default(),
        };
        let libs = vec![a, b];
        let tmp = TempAgdaDir::new("cycle");
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, "").unwrap();
        let paths = library_include_paths(Some(&libraries_file), &libs, std::slice::from_ref(&LibName::new("a")))
            .unwrap();
        assert_eq!(paths, vec![PathBuf::from("/a/src"), PathBuf::from("/b/src")]);
    }

    #[test]
    fn library_include_paths_reports_a_missing_dependency() {
        let a = AgdaLibFile {
            name: LibName::new("a"),
            file: PathBuf::from("/a.agda-lib"),
            above: 0,
            includes: vec![],
            depends: vec![LibName::new("missing")],
            pragmas: Default::default(),
        };
        let libs = vec![a];
        let tmp = TempAgdaDir::new("missingdep");
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, "").unwrap();
        let err =
            library_include_paths(Some(&libraries_file), &libs, std::slice::from_ref(&LibName::new("a"))).unwrap_err();
        assert!(err.errors.iter().any(|e| matches!(&e.1, LibErrorKind::LibNotFound(_, n) if n == &LibName::new("missing"))));
    }

    #[test]
    fn library_include_paths_reports_ambiguity() {
        let a1 = AgdaLibFile { name: LibName::new("a"), file: PathBuf::from("/a1.agda-lib"), above: 0, includes: vec![], depends: vec![], pragmas: Default::default() };
        let a2 = AgdaLibFile { name: LibName::new("a"), file: PathBuf::from("/a2.agda-lib"), above: 0, includes: vec![], depends: vec![], pragmas: Default::default() };
        let libs = vec![a1, a2];
        let tmp = TempAgdaDir::new("ambiguous");
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, "").unwrap();
        let err =
            library_include_paths(Some(&libraries_file), &libs, std::slice::from_ref(&LibName::new("a"))).unwrap_err();
        assert!(err.errors.iter().any(|e| matches!(&e.1, LibErrorKind::AmbiguousLib(..))));
    }

    #[test]
    fn library_include_paths_includes_dot_for_the_current_dir_marker() {
        let tmp = TempAgdaDir::new("dot");
        let libraries_file = tmp.path.join("libraries");
        std::fs::write(&libraries_file, "").unwrap();
        let paths =
            library_include_paths(Some(&libraries_file), &[], std::slice::from_ref(&lib_name_for_current_dir()))
                .unwrap();
        assert_eq!(paths, vec![PathBuf::from(".")]);
    }

    #[test]
    fn classify_builtin_module_examples() {
        let prim_dir = AbsolutePath::from_absolute("/lib/prim");
        let bool_mod = AbsolutePath::from_absolute("/lib/prim/Agda/Builtin/Bool.agda");
        assert_eq!(
            classify_builtin_module(&prim_dir, &bool_mod),
            Some(IsBuiltinModule::IsBuiltinModuleWithSafePostulates)
        );
        let trustme = AbsolutePath::from_absolute("/lib/prim/Agda/Builtin/TrustMe.agda");
        assert_eq!(classify_builtin_module(&prim_dir, &trustme), Some(IsBuiltinModule::IsBuiltinModule));
        let prim = AbsolutePath::from_absolute("/lib/prim/Agda/Primitive.agda");
        assert_eq!(classify_builtin_module(&prim_dir, &prim), Some(IsBuiltinModule::IsAgdaPrimitive));
        let other = AbsolutePath::from_absolute("/lib/prim/Not/A/Builtin.agda");
        assert_eq!(classify_builtin_module(&prim_dir, &other), None);
        let outside = AbsolutePath::from_absolute("/elsewhere/Agda/Builtin/Bool.agda");
        assert_eq!(classify_builtin_module(&prim_dir, &outside), None);
    }
}
