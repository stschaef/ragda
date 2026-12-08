//! Suite definitions: discovery, invocation, and the pass/fail rule.
//!
//! Every function here corresponds to a named Haskell function in the reference
//! repositories.

use std::path::{Path, PathBuf};

use crate::normalise::{
    clean_interaction, clean_output, has_warning, print_program_result, CleanConfig, Dialect,
    ExitCodeRepr,
};
use crate::runner::RunResult;

/// `agdaFileExtensions` (`src/full/Agda/Syntax/Parser.hs:183-184`), longest
/// suffix first so that `stripAnyOfExtensions` semantics are preserved.
pub const AGDA_EXTENSIONS: [&str; 8] = [
    ".lagda.rst",
    ".lagda.tex",
    ".lagda.tree",
    ".lagda.typ",
    ".lagda.org",
    ".lagda.md",
    ".lagda",
    ".agda",
];

/// `dropAgdaExtension` (`src/full/Agda/Interaction/FindFile.hs:265-266`).
pub fn drop_agda_extension(path: &str) -> Option<String> {
    for ext in AGDA_EXTENSIONS {
        if let Some(stem) = path.strip_suffix(ext) {
            return Some(stem.to_owned());
        }
    }
    None
}

#[cfg(test)]
pub fn has_agda_extension(path: &str) -> bool {
    drop_agda_extension(path).is_some()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Suite {
    Succeed,
    Fail,
    Bugs,
    LibSucceed,
    CubicalSucceed,
    UserManual,
    BuildSucceed,
    BuildFail,
    Interaction,
    Compiler,
    LaTeXAndHTML,
    Interactive,
    Internal,
}

impl Suite {
    pub fn name(self) -> &'static str {
        match self {
            Suite::Succeed => "Succeed",
            Suite::Fail => "Fail",
            Suite::Bugs => "Bugs",
            Suite::LibSucceed => "LibSucceed",
            Suite::CubicalSucceed => "CubicalSucceed",
            Suite::UserManual => "UserManual",
            Suite::BuildSucceed => "BuildSucceed",
            Suite::BuildFail => "BuildFail",
            Suite::Interaction => "Interaction",
            Suite::Compiler => "Compiler",
            Suite::LaTeXAndHTML => "LaTeXAndHTML",
            Suite::Interactive => "Interactive",
            Suite::Internal => "Internal",
        }
    }

    pub fn parse(s: &str) -> Option<Suite> {
        let all = Suite::all();
        all.iter()
            .copied()
            .find(|x| x.name().eq_ignore_ascii_case(s))
    }

    pub fn all() -> &'static [Suite] {
        &[
            Suite::Succeed,
            Suite::Fail,
            Suite::Bugs,
            Suite::LibSucceed,
            Suite::CubicalSucceed,
            Suite::UserManual,
            Suite::BuildSucceed,
            Suite::BuildFail,
            Suite::Interaction,
            Suite::Compiler,
            Suite::LaTeXAndHTML,
            Suite::Interactive,
            Suite::Internal,
        ]
    }

    /// Suites the harness can actually drive end to end.
    pub fn runnable(self) -> bool {
        !matches!(
            self,
            Suite::Compiler | Suite::LaTeXAndHTML | Suite::Interactive | Suite::Internal
        )
    }

    /// Default selection: everything runnable that exists in the repo.
    pub fn default_selection() -> Vec<Suite> {
        Suite::all()
            .iter()
            .copied()
            .filter(|s| s.runnable())
            .collect()
    }
}

/// The Agda checkout the suites are read from.
#[derive(Clone, Debug)]
pub struct Repo {
    pub root: PathBuf,
}

impl Repo {
    /// The golden normalisation rules for this repository: Agda's.
    pub fn dialect(&self) -> Result<Dialect, String> {
        Ok(Dialect::Agda)
    }
    pub fn abs(&self, rel: &str) -> PathBuf {
        self.root.join(rel)
    }
}

/// One test case.
#[derive(Clone, Debug)]
pub struct Case {
    pub suite: Suite,
    /// `asTestName` (`test/Utils.hs:266-268`).
    pub name: String,
    /// The tasty path used for the disable filters, e.g. `/all/Succeed/Foo`.
    pub tasty_path: String,
    /// Repo-relative path of the input (an Agda file, or a directory for the
    /// `Build*` suites).
    pub input: String,
    /// Repo-relative test directory the case was found in.
    pub dir: String,
    /// Set when the case cannot be run at all; carries the reason.
    pub preset_skip: Option<String>,
    /// A memory ceiling that upstream imposes with GHC RTS flags.
    pub rts_heap_cap: Option<u64>,
    /// `BuildSucceed` runs each library twice, the second time with `-j`.
    pub parallel_variant: bool,
}

impl Case {
    pub fn base(&self) -> String {
        drop_agda_extension(&self.input).unwrap_or_else(|| self.input.clone())
    }
}

// ---------------------------------------------------------------------------
// discovery
// ---------------------------------------------------------------------------

fn walk(dir: &Path, recursive: bool, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.flatten().collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let p = e.path();
        if p.is_dir() {
            if recursive {
                walk(&p, recursive, out);
            }
        } else {
            out.push(p);
        }
    }
}

/// `getAgdaFilesInDir` (`test/Utils.hs:223-263`) minus the mtime ordering
/// heuristic: we sort by path so that two runs are comparable.
fn agda_files_in(repo: &Repo, rel_dir: &str, recursive: bool) -> Vec<String> {
    let mut files = Vec::new();
    walk(&repo.abs(rel_dir), recursive, &mut files);
    let mut keyed: Vec<(String, String)> = Vec::new();
    for f in files {
        let Ok(rel) = f.strip_prefix(&repo.root) else {
            continue;
        };
        let rel = rel.to_string_lossy().replace('\\', "/");
        if let Some(stem) = drop_agda_extension(&rel) {
            keyed.push((stem, rel));
        }
    }
    // `Map.fromList`: one case per extension-stripped path.
    keyed.sort();
    keyed.dedup_by(|a, b| a.0 == b.0);
    keyed.into_iter().map(|(_, p)| p).collect()
}

fn subdirectories(repo: &Repo, rel_dir: &str) -> Vec<String> {
    let mut out = Vec::new();
    let Ok(entries) = std::fs::read_dir(repo.abs(rel_dir)) else {
        return out;
    };
    let mut entries: Vec<_> = entries.flatten().collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        if e.path().is_dir() {
            out.push(format!("{rel_dir}/{}", e.file_name().to_string_lossy()));
        }
    }
    out
}

/// `asTestName` (`test/Utils.hs:266-268`).
fn as_test_name(test_dir: &str, path: &str) -> String {
    let rel = path.strip_prefix(&format!("{test_dir}/")).unwrap_or(path);
    let stem = drop_agda_extension(rel).unwrap_or_else(|| rel.to_owned());
    stem.replace('/', "-")
}

pub fn interaction_dir(_repo: &Repo) -> &'static str {
    "test/interaction"
}

/// `TMPDIR` for the interaction suite: `export TMPDIR=$(PWD)/highlighting-tmp`
/// (`test/interaction/Makefile:40`).  `$(PWD)` is the environment's, not
/// make's `CURDIR`: the suite runs as `make -C test/interaction` from the
/// repository root, so it is the root.  That is what lets the filter's
/// ` "$(TMPDIR)…"` rule (`:48`) still match after the `$(pwd)` rules
/// (`:46-47`) have run; under `test/interaction` the path would lose its
/// prefix first and keep a `"highlighting-tmp/…"` argument the goldens do
/// not have.
pub fn interaction_tmpdir(repo: &Repo) -> std::path::PathBuf {
    repo.abs("highlighting-tmp")
}

/// Delete the files under `tmpdir` that a transcript's
/// `(agda2-highlight-load-and-delete-action "<path>")` forms name.
fn delete_highlighting_files(transcript: &str, tmpdir: &str) {
    const ACTION: &str = "(agda2-highlight-load-and-delete-action \"";
    for (at, _) in transcript.match_indices(ACTION) {
        let rest = &transcript[at + ACTION.len()..];
        let Some(end) = rest.find('"') else { continue };
        let p = &rest[..end];
        if p.starts_with(tmpdir) && !p.contains("..") {
            let _ = std::fs::remove_file(p);
        }
    }
}

pub fn discover(repo: &Repo, suite: Suite) -> Vec<Case> {
    let mk = |suite: Suite, dir: &str, input: String, skip: Option<String>| {
        let name = as_test_name(dir, &input);
        Case {
            suite,
            tasty_path: format!("/all/{}/{}", suite.name(), name),
            name,
            input,
            dir: dir.to_owned(),
            preset_skip: skip,
            rts_heap_cap: None,
            parallel_variant: false,
        }
    };

    match suite {
        Suite::Succeed => {
            let dir = "test/Succeed";
            agda_files_in(repo, dir, true)
                .into_iter()
                .map(|f| mk(suite, dir, f, None))
                .collect()
        }
        Suite::Fail => {
            let dir = "test/Fail";
            let mut cases: Vec<Case> = agda_files_in(repo, dir, false)
                .into_iter()
                .map(|f| mk(suite, dir, f, None))
                .collect();
            // `Fail/Tests.hs:32,40`: one extra case in a subdirectory.
            let extra = "test/Fail/Issue7678/Issue7678.agda";
            if repo.abs(extra).exists() {
                cases.push(mk(suite, "test/Fail/Issue7678", extra.to_owned(), None));
            }
            // The six "customised" tests (`Fail/Tests.hs:41-50`) run Agda more
            // than once or pick their golden by filesystem case-sensitivity.
            for name in [
                "Issue7953",
                "Issue6465",
                "Issue4671",
                "iSSue5508",
                "Issue2649",
                "NestedProjectRoots",
            ] {
                let mut c = mk(
                    suite,
                    "test/Fail/customised",
                    format!("test/Fail/customised/{name}.agda"),
                    Some("customised driver (Fail/Tests.hs:41-50)".to_owned()),
                );
                c.name = name.to_owned();
                c.tasty_path = format!("/all/Fail/customised/{name}");
                cases.push(c);
            }
            cases
        }
        Suite::Bugs => {
            let dir = "test/Bugs";
            agda_files_in(repo, dir, false)
                .into_iter()
                .map(|f| mk(suite, dir, f, None))
                .collect()
        }
        Suite::LibSucceed => {
            let dir = "test/LibSucceed";
            // `LibSucceed/Tests.hs:26-35`
            let not_tests = [
                "Issue784/",
                "Issue846/",
                "Issue854/",
                "Termination-Sized-DeBruijnBase",
            ];
            let missing = !repo.abs("std-lib/src").exists();
            agda_files_in(repo, dir, true)
                .into_iter()
                .filter(|f| !not_tests.iter().any(|n| f.contains(n)))
                .map(|f| {
                    let skip = missing.then(|| "missing submodule std-lib".to_owned());
                    let mut c = mk(suite, dir, f, skip);
                    c.rts_heap_cap = Some(1536 * 1024 * 1024); // +RTS -M1.5G
                    c
                })
                .collect()
        }
        Suite::CubicalSucceed => {
            let dir = "test/CubicalSucceed";
            // `.gitmodules` maps the `cubical` submodule onto `cubical/`; an
            // uninitialised submodule leaves that directory *present but
            // empty*, so probe for the library's module root rather than the
            // mount point (the same mistake would make `LibSucceed` above
            // report spurious failures).
            let missing = !repo.abs("cubical/Cubical").exists();
            agda_files_in(repo, dir, true)
                .into_iter()
                .map(|f| {
                    let skip = missing.then(|| "missing submodule cubical".to_owned());
                    let mut c = mk(suite, dir, f, skip);
                    c.rts_heap_cap = Some(1536 * 1024 * 1024);
                    c
                })
                .collect()
        }
        Suite::UserManual => {
            let dir = "doc/user-manual";
            agda_files_in(repo, dir, true)
                .into_iter()
                // `UserManual/Tests.hs:35-37`
                .filter(|f| !f.ends_with(".tex") && !f.split('/').any(|c| c == "_build"))
                .map(|f| mk(suite, dir, f, None))
                .collect()
        }
        Suite::BuildSucceed | Suite::BuildFail => {
            let dir = if suite == Suite::BuildSucceed {
                "test/BuildSucceed"
            } else {
                "test/BuildFail"
            };
            let mut cases = Vec::new();
            for sub in subdirectories(repo, dir) {
                let name = sub.rsplit('/').next().unwrap_or(&sub).to_owned();
                cases.push(Case {
                    suite,
                    tasty_path: format!("/all/{}/{}", suite.name(), name),
                    name: name.clone(),
                    input: sub.clone(),
                    dir: dir.to_owned(),
                    preset_skip: None,
                    rts_heap_cap: None,
                    parallel_variant: false,
                });
                if suite == Suite::BuildSucceed {
                    // `BuildSucceed/Tests.hs:30-31`: the same libraries again with `-j`.
                    cases.push(Case {
                        suite,
                        tasty_path: format!("/all/BuildSucceed/Parallel/{name}"),
                        name: format!("Parallel-{name}"),
                        input: sub,
                        dir: dir.to_owned(),
                        preset_skip: None,
                        rts_heap_cap: None,
                        parallel_variant: true,
                    });
                }
            }
            cases
        }
        Suite::Interaction => {
            let dir = interaction_dir(repo);
            let mut cases = Vec::new();
            for f in agda_files_in(repo, dir, false) {
                // Upstream's glob is `*agda` (`test/interaction/Makefile:29`),
                // i.e. `.agda`/`.lagda` only.
                if !(f.ends_with(".agda") || f.ends_with(".lagda")) {
                    continue;
                }
                let base = drop_agda_extension(&f).unwrap_or_else(|| f.clone());
                let has_in = repo.abs(&format!("{base}.in")).exists();
                let has_hs = repo.abs(&format!("{base}.hs")).exists();
                let has_sh = repo.abs(&format!("{base}.sh")).exists();
                let skip = if has_in {
                    None
                } else if has_hs {
                    Some("driver is a Haskell program (X.hs)".to_owned())
                } else if has_sh {
                    Some("driver is a shell script (X.sh)".to_owned())
                } else {
                    // Auxiliary module, not a test.
                    continue;
                };
                cases.push(mk(suite, dir, f, skip));
            }
            cases
        }
        Suite::Compiler => {
            let mut cases = Vec::new();
            for (dir, rec) in [
                ("test/Compiler/simple", false),
                ("test/Compiler/with-stdlib", false),
                ("test/Compiler/special", false),
            ] {
                for f in agda_files_in(repo, dir, rec) {
                    cases.push(mk(
                        suite,
                        dir,
                        f,
                        Some("needs a compiler backend".to_owned()),
                    ));
                }
            }
            cases
        }
        Suite::LaTeXAndHTML => {
            let mut cases = Vec::new();
            for dir in ["test/LaTeXAndHTML/fail", "test/LaTeXAndHTML/succeed"] {
                for f in agda_files_in(repo, dir, false) {
                    cases.push(mk(
                        suite,
                        dir,
                        f,
                        Some("needs the LaTeX/HTML backends".to_owned()),
                    ));
                }
            }
            cases
        }
        Suite::Interactive => {
            let dir = "test/Interactive";
            ["Issue1430", "Naked", "Load"]
                .iter()
                .filter(|_| repo.abs(dir).exists())
                .map(|n| Case {
                    suite,
                    tasty_path: format!("/all/Interactive/{n}"),
                    name: (*n).to_owned(),
                    input: format!("{dir}/{n}.agda"),
                    dir: dir.to_owned(),
                    preset_skip: Some("needs the -I REPL".to_owned()),
                    rts_heap_cap: None,
                    parallel_variant: false,
                })
                .collect()
        }
        Suite::Internal => {
            let mut files = Vec::new();
            walk(&repo.abs("test/Internal"), true, &mut files);
            files
                .into_iter()
                .filter(|p| p.extension().map(|e| e == "hs").unwrap_or(false))
                .filter(|p| !p.ends_with("Tests.hs") && !p.ends_with("Helpers.hs"))
                .map(|p| {
                    let rel = p
                        .strip_prefix(&repo.root)
                        .unwrap_or(&p)
                        .to_string_lossy()
                        .replace('\\', "/");
                    let name = rel
                        .trim_start_matches("test/Internal/")
                        .trim_end_matches(".hs")
                        .replace('/', ".");
                    Case {
                        suite,
                        tasty_path: format!("/all/Internal/{name}"),
                        name,
                        input: rel,
                        dir: "test/Internal".to_owned(),
                        preset_skip: Some(
                            "in-process Haskell test; port as a Rust unit test".to_owned(),
                        ),
                        rts_heap_cap: None,
                        parallel_variant: false,
                    }
                })
                .collect()
        }
    }
}

// ---------------------------------------------------------------------------
// invocation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Plan {
    pub args: Vec<String>,
    /// Absolute working directory.
    pub cwd: PathBuf,
    pub env: Vec<(String, String)>,
    pub stdin: Option<String>,
}

fn read_file(p: &Path) -> Option<String> {
    std::fs::read(p)
        .ok()
        .map(|b| String::from_utf8_lossy(&b).into_owned())
}

/// `X.flags`: whole file, `words`-split (`test/Utils.hs:149-151,160`).
fn flags_for(repo: &Repo, base: &str) -> Vec<String> {
    read_file(&repo.abs(&format!("{base}.flags")))
        .map(|s| s.split_whitespace().map(str::to_owned).collect())
        .unwrap_or_default()
}

/// `X.vars` (`test/Utils.hs:153-158,181-183`).
fn vars_for(repo: &Repo, base: &str) -> Vec<(String, String)> {
    let Some(text) = read_file(&repo.abs(&format!("{base}.vars"))) else {
        return Vec::new();
    };
    text.lines()
        .filter(|l| !l.is_empty())
        .map(|l| match l.split_once('=') {
            Some((k, v)) => (k.to_owned(), v.to_owned()),
            None => (l.to_owned(), String::new()),
        })
        .collect()
}

/// Build the command line for a case. `compile_dir` is the scratch directory
/// passed as `--ghc-flag=-outputdir=…` (`Succeed/Tests.hs:171`).
pub fn plan(repo: &Repo, case: &Case, compile_dir: &Path) -> Plan {
    let base = case.base();
    let flags = flags_for(repo, &base);
    let env = vars_for(repo, &base);
    let root = repo.root.clone();

    match case.suite {
        Suite::Succeed | Suite::UserManual => {
            // `Succeed/Tests.hs:167-180`; UserManual reuses it with different
            // extra options (`UserManual/Tests.hs:45,47`).
            let mut args = vec![
                "-v0".to_owned(),
                format!("-i{}", case.dir),
                "-itest/".to_owned(),
                case.input.clone(),
                "-vimpossible:10".to_owned(),
                "-vwarning:1".to_owned(),
                "--double-check".to_owned(),
            ];
            args.push(format!("--ghc-flag=-outputdir={}", compile_dir.display()));
            args.push(
                if case.name == "Issue481" {
                    "--no-default-libraries"
                } else {
                    "--no-libraries"
                }
                .to_owned(),
            );
            args.push("--ignore-interfaces".to_owned());
            if case.suite == Suite::Succeed {
                args.push("--vim".to_owned());
            }
            args.extend(flags);
            Plan {
                args,
                cwd: root,
                env,
                stdin: None,
            }
        }
        Suite::Fail => {
            // `Fail/Tests.hs:79-83`.
            let mut args = vec![
                "-v0".to_owned(),
                "-vwarning:1".to_owned(),
                format!("-i{}", case.dir),
                "-itest/".to_owned(),
                case.input.clone(),
                "--ignore-interfaces".to_owned(),
                "--no-libraries".to_owned(),
                "--double-check".to_owned(),
            ];
            args.extend(flags);
            Plan {
                args,
                cwd: root,
                env,
                stdin: None,
            }
        }
        Suite::Bugs => {
            // `Bugs/Tests.hs:59-62`.
            let mut args = vec![
                "-v0".to_owned(),
                format!("-i{}", case.dir),
                "-itest/".to_owned(),
                case.input.clone(),
                "--ignore-interfaces".to_owned(),
                "--no-libraries".to_owned(),
                "-vwarning:1".to_owned(),
            ];
            args.extend(flags);
            Plan {
                args,
                cwd: root,
                env,
                stdin: None,
            }
        }
        Suite::LibSucceed => {
            // `LibSucceed/Tests.hs:80-85`. The RTS heap cap becomes `--max-rss`.
            Plan {
                args: vec![
                    "-v0".to_owned(),
                    format!("-i{}", case.dir),
                    "-istd-lib/src".to_owned(),
                    "--no-libraries".to_owned(),
                    case.input.clone(),
                ],
                cwd: root,
                env,
                stdin: None,
            }
        }
        Suite::CubicalSucceed => {
            // `CubicalSucceed/Tests.hs:73-79`.
            Plan {
                args: vec![
                    "-v0".to_owned(),
                    format!("-i{}", case.dir),
                    "-icubical".to_owned(),
                    "--no-libraries".to_owned(),
                    "--cubical".to_owned(),
                    case.input.clone(),
                ],
                cwd: root,
                env,
                stdin: None,
            }
        }
        Suite::BuildSucceed | Suite::BuildFail => {
            // `BuildSucceed/Tests.hs:64-77`, `BuildFail/Tests.hs:52-67`.
            // Flags and vars come from one level *above* the library directory.
            let parent_base = format!("{}/{}", case.dir, case.name.trim_start_matches("Parallel-"));
            let flags = flags_for(repo, &parent_base);
            let env = vars_for(repo, &parent_base);
            let mut args = vec!["--build-library".to_owned()];
            if case.suite == Suite::BuildSucceed {
                args.push("-v0".to_owned());
            }
            args.extend([
                "-vimpossible:10".to_owned(),
                "-vwarning:1".to_owned(),
                "--double-check".to_owned(),
                format!("--ghc-flag=-outputdir={}", compile_dir.display()),
                "--ignore-interfaces".to_owned(),
                "--vim".to_owned(),
            ]);
            if case.parallel_variant {
                args.push("-j".to_owned());
            }
            args.extend(flags);
            Plan {
                args,
                cwd: repo.abs(&case.input),
                env,
                stdin: None,
            }
        }
        Suite::Interaction => {
            let dir = interaction_dir(repo);
            let mut args = vec![
                "-v0".to_owned(),
                "-i".to_owned(),
                ".".to_owned(),
                "-i".to_owned(),
                "..".to_owned(),
                "--interaction".to_owned(),
                "--ignore-interfaces".to_owned(),
                "--no-default-libraries".to_owned(),
                "--color=never".to_owned(),
            ];
            // `test/interaction/Makefile:93-95`: per-case extra arguments.
            match case.name.as_str() {
                "Issue639" => args.push("--safe".to_owned()),
                "Issue1785" => args.push("--library-file=issue1785.libs".to_owned()),
                _ => {}
            }
            let script = read_file(&repo.abs(&format!("{}.in", case.base()))).unwrap_or_default();
            let file_name = case
                .input
                .rsplit('/')
                .next()
                .unwrap_or(&case.input)
                .to_owned();
            let stdin = transform_in_script(&script, &file_name, &repo.abs(dir));
            // `Makefile:40`, `export TMPDIR=$(PWD)/highlighting-tmp`, and
            // `:103`, `mkdir -p $(TMPDIR)`: the binary writes its `Indirect`
            // highlighting files there, and the filter (`:44`) strips the
            // ` "$(TMPDIR)…"` argument that names them.
            let tmpdir = interaction_tmpdir(repo);
            let _ = std::fs::create_dir_all(&tmpdir);
            let mut env = env;
            env.push(("TMPDIR".to_owned(), tmpdir.display().to_string()));
            Plan {
                args,
                cwd: repo.abs(dir),
                env,
                stdin: Some(stdin),
            }
        }
        Suite::Compiler | Suite::LaTeXAndHTML | Suite::Interactive | Suite::Internal => Plan {
            args: vec![case.input.clone()],
            cwd: root,
            env,
            stdin: None,
        },
    }
}

/// The `sed` pipeline of `test/interaction/Makefile:57-67`.
pub fn transform_in_script(script: &str, agda_file: &str, dir: &Path) -> String {
    let full = format!("{}/{}", dir.display(), agda_file);
    script
        .lines()
        .map(|line| {
            let mut l = line.replace("ioTCM", "IOTCM");
            l = l.replace("cmd_give", "(cmd_give WithoutForce)");
            l = l.replace("cmd_", "Cmd_");
            l = l.replace("showImplicitArgs", "ShowImplicitArgs");
            l = l.replace("toggleImplicitArgs", "ToggleImplicitArgs");
            l = l.replace("top_command", "IOTCM currentFile None Indirect");
            l = rewrite_goal_command(&l);
            l = l.replace("currentFullPath", &format!("\"{full}\""));
            l = l.replace("currentFile", &format!("\"{agda_file}\""));
            l
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// `s/goal_command N (c) "s"/IOTCM currentFile None Indirect (c N noRange "s")/`
/// and its unparenthesised variant (`Makefile:64-65`).
fn rewrite_goal_command(line: &str) -> String {
    let Some(p) = line.find("goal_command ") else {
        return line.to_owned();
    };
    let rest = &line[p + "goal_command ".len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        return line.to_owned();
    }
    let rest = &rest[digits.len()..];
    let Some(rest) = rest.strip_prefix(' ') else {
        return line.to_owned();
    };
    let (cmd, rest) = if let Some(inner) = rest.strip_prefix('(') {
        match inner.find(')') {
            Some(q) => (inner[..q].to_owned(), &inner[q + 1..]),
            None => return line.to_owned(),
        }
    } else {
        match rest.find(' ') {
            Some(q) => (rest[..q].to_owned(), &rest[q..]),
            None => return line.to_owned(),
        }
    };
    let Some(rest) = rest.strip_prefix(' ') else {
        return line.to_owned();
    };
    if !rest.starts_with('"') {
        return line.to_owned();
    }
    let Some(end) = rest[1..].find('"') else {
        return line.to_owned();
    };
    let arg = &rest[..end + 2];
    let tail = &rest[end + 2..];
    format!(
        "{}IOTCM currentFile None Indirect ({cmd} {digits} noRange {arg}){tail}",
        &line[..p]
    )
}

// ---------------------------------------------------------------------------
// verdict
// ---------------------------------------------------------------------------

/// How the golden and the actual output are compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareMode {
    /// `textDiff` (`test/Utils.hs:361-367`): whitespace-insensitive.
    Words,
    /// `diff -q -b` (`test/interaction/Makefile:141`): line structure matters,
    /// the amount of whitespace within a line does not.
    LinesIgnoringSpaceAmount,
}

pub struct Comparison {
    pub expected: String,
    pub actual: String,
    pub mode: CompareMode,
    /// Path of the golden file, when the case has one on disk.
    pub golden_path: Option<PathBuf>,
    /// True when the golden file was expected but missing.
    pub golden_missing: bool,
}

impl Comparison {
    pub fn passes(&self) -> bool {
        if self.golden_missing {
            return false;
        }
        match self.mode {
            CompareMode::Words => crate::normalise::words_equal(&self.expected, &self.actual),
            CompareMode::LinesIgnoringSpaceAmount => {
                let a: Vec<&str> = self.expected.lines().collect();
                let b: Vec<&str> = self.actual.lines().collect();
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| crate::normalise::words_equal(x, y))
            }
        }
    }
}

/// Compute the golden text and the actual text for a finished run, following
/// the driver of the case's suite.
pub fn verdict(repo: &Repo, case: &Case, run: &RunResult, cfg: &CleanConfig) -> Comparison {
    let base = case.base();
    let exit = run.exit_code.unwrap_or(-1);
    let stdout = clean_output(&run.stdout, cfg);
    let stderr = clean_output(&run.stderr, cfg);
    let ppr = print_program_result(ExitCodeRepr::from_status(exit), &stdout, &stderr);

    match case.suite {
        Suite::Succeed | Suite::UserManual | Suite::BuildSucceed => {
            let warn_path = if case.suite == Suite::BuildSucceed {
                repo.abs(&format!("{}.warn", case.input))
            } else {
                repo.abs(&format!("{base}.warn"))
            };
            let warn_file = read_file(&warn_path);
            let actual = if exit == 0 {
                if warn_file.is_some() || has_warning(&stdout) {
                    stdout
                } else {
                    "AGDA_SUCCESS\n\n".to_owned()
                }
            } else {
                format!("AGDA_UNEXPECTED_FAIL\n\n{ppr}")
            };
            Comparison {
                expected: warn_file
                    .clone()
                    .unwrap_or_else(|| "AGDA_SUCCESS\n\n".to_owned()),
                actual,
                mode: CompareMode::Words,
                golden_path: warn_file.is_some().then_some(warn_path),
                golden_missing: false,
            }
        }
        Suite::Fail | Suite::BuildFail => {
            let err_path = if case.suite == Suite::BuildFail {
                repo.abs(&format!("{}.err", case.input))
            } else {
                repo.abs(&format!("{base}.err"))
            };
            let golden = read_file(&err_path);
            // `expectFail` (`Fail/Tests.hs:283-289`).
            let actual = if exit == 0 {
                format!("AGDA_UNEXPECTED_SUCCESS\n\n{ppr}")
            } else if exit == 42 {
                stdout
            } else {
                ppr
            };
            Comparison {
                expected: golden.clone().unwrap_or_default(),
                actual,
                mode: CompareMode::Words,
                golden_path: Some(err_path),
                golden_missing: golden.is_none(),
            }
        }
        Suite::Bugs => {
            // `Bugs/Tests.hs:50-67`.
            let warn = read_file(&repo.abs(&format!("{base}.warn")));
            let err = read_file(&repo.abs(&format!("{base}.err")));
            let expected = match (&warn, &err) {
                (Some(w), None) => w.clone(),
                (None, Some(e)) => e.clone(),
                (None, None) => "AGDA_SUCCESS\n\n".to_owned(),
                (Some(_), Some(_)) => {
                    "<both .warn and .err present: upstream errors out>".to_owned()
                }
            };
            let actual = if exit == 0 {
                if has_warning(&stdout) {
                    stdout
                } else {
                    "AGDA_SUCCESS\n\n".to_owned()
                }
            } else {
                format!("AGDA_FAILURE\n\n{ppr}")
            };
            Comparison {
                expected,
                actual,
                mode: CompareMode::Words,
                golden_path: None,
                golden_missing: false,
            }
        }
        Suite::LibSucceed | Suite::CubicalSucceed => {
            // `LibSucceed/Tests.hs:71-72,87-93`: the golden is synthetic.
            let actual = if exit == 0 {
                "AGDA_SUCCESS".to_owned()
            } else {
                format!("AGDA_UNEXPECTED_FAIL\n\n{ppr}")
            };
            Comparison {
                expected: "AGDA_SUCCESS".to_owned(),
                actual,
                mode: CompareMode::Words,
                golden_path: None,
                golden_missing: false,
            }
        }
        Suite::Interaction => {
            let out_path = repo.abs(&format!("{base}.out"));
            let golden = read_file(&out_path);
            // The Makefile merges stderr into stdout (`Makefile:69`).
            let merged = format!("{}{}", run.stdout, run.stderr);
            let tmpdir = interaction_tmpdir(repo).display().to_string();
            // The Emacs mode deletes each file as it reads it, and the
            // Makefile (`:111`) removes the directory: do the former for the
            // files this run's transcript names.
            delete_highlighting_files(&merged, &tmpdir);
            let actual = clean_interaction(&merged, cfg, &tmpdir);
            Comparison {
                expected: golden.clone().unwrap_or_default(),
                actual,
                mode: CompareMode::LinesIgnoringSpaceAmount,
                golden_path: Some(out_path),
                golden_missing: golden.is_none(),
            }
        }
        Suite::Compiler | Suite::LaTeXAndHTML | Suite::Interactive | Suite::Internal => {
            Comparison {
                expected: String::new(),
                actual: String::new(),
                mode: CompareMode::Words,
                golden_path: None,
                golden_missing: false,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extensions() {
        assert_eq!(drop_agda_extension("a/B.agda").as_deref(), Some("a/B"));
        assert_eq!(drop_agda_extension("a/B.lagda.md").as_deref(), Some("a/B"));
        assert_eq!(drop_agda_extension("a/B.lagda.tex").as_deref(), Some("a/B"));
        assert_eq!(drop_agda_extension("a/B.hs"), None);
        assert!(has_agda_extension("x.lagda.tree"));
    }

    #[test]
    fn test_names_join_directories_with_dashes() {
        assert_eq!(
            as_test_name("test/Succeed", "test/Succeed/OpaqueImport/A.agda"),
            "OpaqueImport-A"
        );
        assert_eq!(as_test_name("test/Fail", "test/Fail/Issue1.agda"), "Issue1");
    }

    #[test]
    fn goal_command_rewrite() {
        assert_eq!(
            rewrite_goal_command("goal_command 0 (Cmd_refine_or_intro False) \"\""),
            "IOTCM currentFile None Indirect (Cmd_refine_or_intro False 0 noRange \"\")"
        );
        assert_eq!(
            rewrite_goal_command("goal_command 1 Cmd_give \"x\""),
            "IOTCM currentFile None Indirect (Cmd_give 1 noRange \"x\")"
        );
        assert_eq!(rewrite_goal_command("nothing here"), "nothing here");
    }

    #[test]
    fn in_script_transformation() {
        let got = transform_in_script(
            "top_command (cmd_load currentFile [])",
            "Allto.agda",
            Path::new("/w"),
        );
        assert_eq!(
            got,
            "IOTCM \"Allto.agda\" None Indirect (Cmd_load \"Allto.agda\" [])"
        );
    }

    #[test]
    fn in_script_expands_give_and_full_path() {
        let got = transform_in_script(
            "ioTCM currentFullPath None Indirect (cmd_give)",
            "A.agda",
            Path::new("/w"),
        );
        assert_eq!(
            got,
            "IOTCM \"/w/A.agda\" None Indirect ((Cmd_give WithoutForce))"
        );
    }
}
