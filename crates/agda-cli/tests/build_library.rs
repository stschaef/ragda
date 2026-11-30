#![forbid(unsafe_code)]
//! `--build-library` without `-j` (`Agda.Interaction.BuildLibrary`'s
//! `checkModule Nothing`): the order and text of the `Checking` lines, the
//! warnings each module reports as it finishes and the final
//! `printAccumulatedWarnings` block, which failure ends the run, and the exit
//! codes.  Each expected transcript is what `agda` 2.9.0 prints for the same
//! library (stdout and stderr together), with the library's directory
//! written `$D`.

use std::path::{Path, PathBuf};
use std::process::Command;

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

/// A library `t` with `include: src` and the given files under `src/`, in a
/// directory of its own, with an `AGDA_DIR` that names no library.
struct Library {
    dir: PathBuf,
}

impl Library {
    fn new(tag: &str, files: &[(&str, &str)]) -> Library {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "ragda-buildlib-{}-{tag}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.subsec_nanos())
                .unwrap_or(0)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("library dir");
        std::fs::create_dir_all(dir.join("agda-dir")).expect("agda dir");
        std::fs::write(dir.join("agda-dir/libraries"), "").expect("libraries");
        std::fs::write(dir.join("agda-dir/defaults"), "").expect("defaults");
        std::fs::write(dir.join("t.agda-lib"), "name: t\ninclude: src\n").expect(".agda-lib");
        for (name, body) in files {
            let p = dir.join("src").join(name);
            std::fs::create_dir_all(p.parent().expect("parent")).expect("module dir");
            std::fs::write(p, body).expect("module");
        }
        let dir = dir.canonicalize().expect("canonical");
        Library { dir }
    }

    /// `ragda --build-library` in the library's root: the exit code, and
    /// stdout and stderr with the library's directory written `$D`.
    fn build(&self) -> (i32, String, String) {
        let out = Command::new(RAGDA)
            .arg("--build-library")
            .current_dir(&self.dir)
            .env("AGDA_DIR", self.dir.join("agda-dir"))
            .env("RAGDA_IFACE_DIR", self.dir.join("_build"))
            .output()
            .expect("the binary under test should be runnable");
        let d = self.dir.to_string_lossy().into_owned();
        let text = |b: &[u8]| String::from_utf8_lossy(b).replace(&d, "$D");
        (out.status.code().expect("not killed by a signal"), text(&out.stdout), text(&out.stderr))
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Each file's cone is checked depth first under it, its imports indented by
/// the depth of the import stack, and each module's warnings are printed as
/// it finishes, under the frame of the import that checked it; a file checked
/// as an import of an earlier one is not announced again.
#[test]
fn modules_are_announced_and_report_in_upstreams_order() {
    let lib = Library::new(
        "order",
        &[
            ("A.agda", "module A where\nimport B\nprivate\n"),
            ("B.agda", "module B where\nimport D\npostulate\n"),
            ("C.agda", "module C where\nabstract\n"),
            (
                "D.agda",
                "module D where\nopen import Agda.Builtin.Nat\nf : Nat -> Nat\nf zero = zero\nf (suc n) = n\nf zero = zero\n",
            ),
        ],
    );
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 0, "{stdout}{stderr}");
    let expected = "\
Checking A ($D/src/A.agda).
 Checking B ($D/src/B.agda).
  Checking D ($D/src/D.agda).

$D/src/D.agda:6.1-14: warning: -W[no]UnreachableClauses
Unreachable clause
when checking the definition of f

$D/src/B.agda:3.1-10: warning: -W[no]EmptyPostulate
Empty postulate block.
when scope checking the declaration
  import B

$D/src/A.agda:3.1-8: warning: -W[no]EmptyPrivate
Empty private block.
Checking C ($D/src/C.agda).

$D/src/C.agda:2.1-9: warning: -W[no]EmptyAbstract
Empty abstract block.

———— All done; warnings encountered ————————————————————————

$D/src/D.agda:6.1-14: warning: -W[no]UnreachableClauses
Unreachable clause
when checking the definition of f

$D/src/C.agda:2.1-9: warning: -W[no]EmptyAbstract
Empty abstract block.

$D/src/B.agda:3.1-10: warning: -W[no]EmptyPostulate
Empty postulate block.
when scope checking the declaration
  import B

$D/src/A.agda:3.1-8: warning: -W[no]EmptyPrivate
Empty private block.
";
    assert_eq!(stdout, expected);
    // A second run finds every module current: nothing is checked.
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 0, "{stdout}{stderr}");
    assert!(!stdout.contains("Checking"), "{stdout}");
}

/// A module shared by two files' cones, deeper in the second: checked once,
/// where the first file's chase reaches it.
#[test]
fn a_shared_module_is_checked_once_where_it_is_first_reached() {
    let lib = Library::new(
        "shared",
        &[
            ("A.agda", "module A where\nimport Sub.X\nimport C\n"),
            ("C.agda", "module C where\nimport Sub.Y\n"),
            ("Sub/X.agda", "module Sub.X where\nimport Sub.Y\nimport Sub.Z\n"),
            ("Sub/Y.agda", "module Sub.Y where\nimport Sub.Z\nprivate\n"),
            ("Sub/Z.agda", "module Sub.Z where\npostulate Z : Set\n"),
        ],
    );
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 0, "{stdout}{stderr}");
    let expected = "\
Checking A ($D/src/A.agda).
 Checking Sub.X ($D/src/Sub/X.agda).
  Checking Sub.Y ($D/src/Sub/Y.agda).
   Checking Sub.Z ($D/src/Sub/Z.agda).

$D/src/Sub/Y.agda:3.1-8: warning: -W[no]EmptyPrivate
Empty private block.
when scope checking the declaration
  import Sub.Y
 Checking C ($D/src/C.agda).

———— All done; warnings encountered ————————————————————————

$D/src/Sub/Y.agda:3.1-8: warning: -W[no]EmptyPrivate
Empty private block.
when scope checking the declaration
  import Sub.Y
";
    assert_eq!(stdout, expected);
}

/// The first failure in the chase ends the run: `E`, which also fails and
/// sorts later, and `C`, imported after `D`, are never reached.
#[test]
fn the_first_failure_of_the_chase_is_the_runs_error() {
    let lib = Library::new(
        "fail",
        &[
            ("A.agda", "module A where\nimport B\n"),
            ("B.agda", "module B where\nimport D\nimport C\n"),
            ("C.agda", "module C where\npostulate X : Set\n"),
            ("D.agda", "module D where\nopen import Agda.Builtin.Nat\nx : Nat\nx = Set\n"),
            ("E.agda", "module E where\nopen import Agda.Builtin.Nat\ny : Nat\ny = Set\n"),
        ],
    );
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 42, "{stdout}{stderr}");
    let expected = "\
Checking A ($D/src/A.agda).
 Checking B ($D/src/B.agda).
  Checking D ($D/src/D.agda).
$D/src/D.agda:4.5-8: error: [UnequalTypes]
The type
  Set₁
is not a subtype of
  Nat
when checking that the expression Set has type Nat
";
    assert_eq!(format!("{stdout}{stderr}"), expected);
}

/// A failing file after a file that checked: the error is its own, and the
/// files after it are not announced.
#[test]
fn a_failing_file_stops_the_files_after_it() {
    let lib = Library::new(
        "failfile",
        &[
            ("A.agda", "module A where\npostulate X : Set\n"),
            ("B.agda", "module B where\nimport A\nopen import Agda.Builtin.Nat\nx : Nat\nx = Set\n"),
            ("C.agda", "module C where\nimport A\n"),
        ],
    );
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 42, "{stdout}{stderr}");
    let expected = "\
Checking A ($D/src/A.agda).
Checking B ($D/src/B.agda).
$D/src/B.agda:5.5-8: error: [UnequalTypes]
The type
  Set₁
is not a subtype of
  Nat
when checking that the expression Set has type Nat
";
    assert_eq!(format!("{stdout}{stderr}"), expected);
}

/// A module this build cannot check (`--cohesion`, which `agda` accepts) is
/// a refusal of the whole run, never an accept, and nothing after it is
/// announced.
#[test]
fn a_module_this_build_refuses_refuses_the_run() {
    let lib = Library::new(
        "refuse",
        &[
            ("A.agda", "module A where\nimport B\n"),
            ("B.agda", "module B where\npostulate X : Set\n"),
            ("C.agda", "{-# OPTIONS --cohesion #-}\nmodule C where\npostulate Y : Set\n"),
            ("D.agda", "module D where\nimport B\n"),
        ],
    );
    let (code, stdout, stderr) = lib.build();
    assert_eq!(code, 86, "{stdout}{stderr}");
    assert_eq!(
        stdout,
        "Checking A ($D/src/A.agda).\n Checking B ($D/src/B.agda).\nChecking C ($D/src/C.agda).\n"
    );
    assert!(stderr.contains("ragda: unimplemented: "), "{stderr}");
}
