#![forbid(unsafe_code)]
//! Runs that share an interface directory: per-module runs, a run that checks
//! a whole cone from source, and several of them at once.
//!
//! `Interaction/Imports.hs` writes a module's interface once, in the run that
//! checked it (`writeInterface`, `:1317`), and a stored interface that is
//! still valid is used, never rewritten (`getStoredInterface`, `:980`).  Here
//! a module has two records -- the answer for a run on the module itself and
//! the image its importers install (`crate::iface::import_path_for`) -- and
//! the properties checked are the ones that used to fail:
//!
//! * a run on `M` never replaces the image importers of `M` have recorded;
//! * every run writes the same image for the same module, so runs that race
//!   to write one agree;
//! * what is printed does not depend on who wrote the images.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

/// A diamond over a base with builtins, a `syntax`, a generalised variable, a
/// record and a `with`: names the type checker mints, mutual blocks and
/// notation parts all end up in the images.
const SOURCES: &[(&str, &str)] = &[
    (
        "RaceA",
        "\
module RaceA where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

variable
  n m : Nat

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open Pair public

double : Nat → Nat
double zero = zero
double (suc k) = suc (suc (double k))

pick : Nat → Nat → Nat → Nat
pick a b c = b
syntax pick a b c = a ⟨ b ⟩ c

cong : (f : Nat → Nat) → n ≡ m → f n ≡ f m
cong f refl = refl
",
    ),
    (
        "RaceB",
        "\
module RaceB where
open import RaceA

half : Nat → Nat
half zero = zero
half (suc zero) = zero
half (suc (suc k)) = suc (half k)

half-double : ∀ k → half (double k) ≡ k
half-double zero = refl
half-double (suc k) = cong suc (half-double k)
",
    ),
    (
        "RaceC",
        "\
module RaceC where
open import RaceA

isZero : Nat → Nat
isZero k with double k
... | zero = 1
... | suc _ = 0

swap : Pair Nat Nat → Pair Nat Nat
swap p = snd p , fst p

mid : Nat
mid = 1 ⟨ 2 ⟩ 3

sym : n ≡ m → m ≡ n
sym refl = refl
",
    ),
    (
        "RaceD",
        "\
module RaceD where
open import RaceB
open import RaceC
open import RaceA

both : half (double 2) ≡ mid
both = refl
",
    ),
    (
        "RaceE",
        "\
module RaceE where
open import RaceD
open import RaceA
open import RaceB
open import RaceC

again : half (double 4) ≡ double mid
again = refl
",
    ),
];

struct Lib {
    dir: PathBuf,
}

/// What one run said: exit code, stdout, stderr without the trace, and the
/// trace's `import.iface:` lines.
#[derive(Debug, PartialEq, Eq, Clone)]
struct Said {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Lib {
    fn new(tag: &str) -> Lib {
        let dir = std::env::temp_dir().join(format!(
            "ragda-race-{}-{}-{}",
            std::process::id(),
            tag,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.subsec_nanos())
                .unwrap_or(0)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("temp dir");
        for (m, text) in SOURCES {
            std::fs::write(dir.join("src").join(format!("{m}.agda")), text).expect("source");
        }
        Lib { dir }
    }

    fn cache(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    /// One run on module `m`, its interfaces (the primitive library's too)
    /// under `cache`.
    fn run(&self, cache: &Path, m: &str) -> (Said, Vec<String>) {
        let out = Command::new(RAGDA)
            .arg("-v1")
            .arg(format!("{m}.agda"))
            .current_dir(self.dir.join("src"))
            .env("RAGDA_IFACE_DIR", cache.join("iface"))
            .env("RAGDA_PRIM_IFACE_DIR", cache.join("prim"))
            .output()
            .expect("the binary under test should be runnable");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let trace = err
            .lines()
            .filter_map(|l| l.split("import.iface: ").nth(1).map(str::to_owned))
            .collect();
        let stderr = err
            .lines()
            .filter(|l| !l.starts_with("ragda: -v: "))
            .map(|l| format!("{l}\n"))
            .collect();
        // `chaseMsg`'s `Checking M (file).` lines (verbosity 1) say which
        // modules a run checked rather than loaded, which is exactly what
        // differs between the runs compared here; they are not a verdict.
        let stdout: String = String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter(|l| !(l.trim_start().starts_with("Checking ") && l.ends_with(").")))
            .map(|l| format!("{l}\n"))
            .collect();
        (
            Said {
                code: out.status.code().expect("not killed by a signal"),
                stdout,
                stderr,
            },
            trace,
        )
    }
}

impl Drop for Lib {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Every image under `cache`, by its path below it: its bytes and when it was
/// last written.
fn images(cache: &Path) -> BTreeMap<String, (Vec<u8>, std::time::SystemTime)> {
    let mut out = BTreeMap::new();
    let mut work = vec![cache.to_path_buf()];
    while let Some(d) = work.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                work.push(p);
            } else if p.extension().is_some_and(|x| x == "agdai") {
                let rel = p.strip_prefix(cache).unwrap().to_string_lossy().into_owned();
                let when = e.metadata().and_then(|m| m.modified()).expect("mtime");
                out.insert(rel, (std::fs::read(&p).expect("image"), when));
            }
        }
    }
    out
}

/// Is this image one importers install (as opposed to a main-file answer)?
/// The primitive library's images are all of that kind.
fn is_import_image(rel: &str) -> bool {
    rel.ends_with(".import.agdai") || rel.starts_with("prim")
}

const ORDER: &[&str] = &["RaceA", "RaceB", "RaceC", "RaceD", "RaceE"];

/// The reference: each module in dependency order, one run at a time.
fn serial(lib: &Lib) -> (PathBuf, BTreeMap<&'static str, Said>) {
    let cache = lib.cache("serial");
    let mut said = BTreeMap::new();
    for m in ORDER {
        let (s, trace) = lib.run(&cache, m);
        assert_eq!(s.code, 0, "{m}: {s:?} {trace:?}");
        assert!(
            !trace.iter().any(|l| l.contains(" for import Race")),
            "{m} re-checked an import whose own run had finished: {trace:?}"
        );
        said.insert(*m, s);
    }
    (cache, said)
}

fn assert_same_import_images(what: &str, reference: &Path, cache: &Path) {
    let want = images(reference);
    let got = images(cache);
    let names = |m: &BTreeMap<String, _>| -> Vec<String> {
        m.keys().filter(|k| is_import_image(k)).cloned().collect()
    };
    assert_eq!(names(&want), names(&got), "{what}: a different set of import images");
    for k in names(&want) {
        assert!(
            want[&k].0 == got[&k].0,
            "{what}: {k} is not the image the serial runs wrote"
        );
    }
}

#[test]
fn per_module_runs_after_a_whole_cone_run_rewrite_no_import_image() {
    let lib = Lib::new("cone-first");
    let (reference, serial_said) = serial(&lib);

    // One run checks the whole cone from source and writes an image for every
    // module of it.
    let cache = lib.cache("cone-first");
    let (s, trace) = lib.run(&cache, "RaceE");
    assert_eq!(s, serial_said["RaceE"], "{trace:?}");
    for m in &ORDER[..4] {
        assert!(
            trace.iter().any(|l| l.starts_with("wrote ") && l.contains(&format!(" for import {m} "))),
            "the cone run wrote no image for {m}: {trace:?}"
        );
    }
    assert_same_import_images("after the cone run", &reference, &cache);
    let before = images(&cache);

    // Then each module's own run.  It finds no answer for itself (the cone
    // run wrote import images), checks its module over the images that are
    // there, and leaves every one of them alone -- its own module's included.
    //
    // Not in dependency order, which is what makes this a test: `RaceD` runs
    // right after `RaceA`, over the images the cone run wrote for `RaceB` and
    // `RaceC`.  When `RaceA`'s run replaced `RaceA`'s image with its own,
    // those two had been checked against an image that was gone, and
    // `RaceD`'s run checked both again from source.
    for m in ["RaceA", "RaceD", "RaceC", "RaceB", "RaceE"] {
        let (s, trace) = lib.run(&cache, m);
        assert_eq!(s, serial_said[m], "{m} said something else: {trace:?}");
        assert!(
            !trace.iter().any(|l| l.contains(" for import ")),
            "{m} re-checked an import: {trace:?}"
        );
        assert!(
            !trace.iter().any(|l| l.contains("was not loaded from the image")),
            "{m} found a stale import: {trace:?}"
        );
    }
    let after = images(&cache);
    for (k, (bytes, when)) in &before {
        if is_import_image(k) {
            assert!(after[k].0 == *bytes, "{k} was replaced by a different image");
            assert_eq!(after[k].1, *when, "{k} was rewritten");
        }
    }
    // And a second pass is answered warm.
    for m in ORDER {
        let (s, trace) = lib.run(&cache, m);
        assert_eq!(s, serial_said[m]);
        assert!(trace.iter().any(|l| l.starts_with("loaded ")), "{m}: {trace:?}");
    }
}

#[test]
fn concurrent_runs_over_one_directory_agree_with_serial_ones() {
    let lib = Lib::new("concurrent");
    let (reference, serial_said) = serial(&lib);

    // Everything at once into an empty directory: each run checks its cone
    // from source and they race to write the same images.
    let cache = lib.cache("concurrent");
    let jobs = ["RaceE", "RaceD", "RaceC", "RaceB", "RaceD", "RaceE", "RaceA", "RaceC"];
    let said: Vec<(&str, Said, Vec<String>)> = std::thread::scope(|sc| {
        let handles: Vec<_> = jobs
            .iter()
            .map(|m| {
                let (lib, cache) = (&lib, &cache);
                sc.spawn(move || {
                    let (s, t) = lib.run(cache, m);
                    (*m, s, t)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a run panicked")).collect()
    });
    for (m, s, trace) in &said {
        assert_eq!(*s, serial_said[m], "{m} said something else: {trace:?}");
    }
    assert_same_import_images("after the concurrent runs", &reference, &cache);

    // Whatever order the writes landed in, the directory is now what the
    // serial runs left: every module's run is answered without checking an
    // import again, and writes no import image.
    let before = images(&cache);
    for m in ORDER {
        let (s, trace) = lib.run(&cache, m);
        assert_eq!(s, serial_said[m]);
        assert!(
            !trace.iter().any(|l| l.contains(" for import ")),
            "{m} re-checked an import: {trace:?}"
        );
    }
    let after = images(&cache);
    for (k, (bytes, when)) in &before {
        if is_import_image(k) {
            assert!(after[k].0 == *bytes, "{k} was replaced by a different image");
            assert_eq!(after[k].1, *when, "{k} was rewritten");
        }
    }
}

/// An import image is certified by the per-module audit only: it says the
/// module may be installed under an importer, which audits the whole state
/// again.  It is not the main-file certificate, so a run on the module itself
/// must check the module however that record reaches it.
#[test]
fn an_import_image_is_never_the_answer_for_a_run_on_the_module() {
    let lib = Lib::new("role");
    let cache = lib.cache("role");
    let (s, _) = lib.run(&cache, "RaceE");
    assert_eq!(s.code, 0);

    // `RaceB` has an import image and no answer.
    let import = images(&cache)
        .into_keys()
        .find(|k| k.contains("RaceB-") && k.ends_with(".import.agdai"))
        .expect("an import image for RaceB");
    let (s, trace) = lib.run(&cache, "RaceB");
    assert_eq!(s.code, 0);
    assert!(!trace.iter().any(|l| l.starts_with("loaded ")), "{trace:?}");
    assert!(trace.iter().any(|l| l.starts_with("wrote ")), "{trace:?}");

    // Put where the answer lives, it is refused by name and the module is
    // checked.
    let answer = import.replace(".import.agdai", ".agdai");
    std::fs::copy(cache.join(&import), cache.join(&answer)).expect("copy");
    let (s, trace) = lib.run(&cache, "RaceB");
    assert_eq!(s.code, 0);
    assert!(
        trace.iter().any(|l| l.contains("written for an import")),
        "an import image was not refused as an answer: {trace:?}"
    );
    assert!(!trace.iter().any(|l| l.starts_with("loaded ")), "{trace:?}");
}

/// A type error's body is rendered from a second run of the file
/// (`pipeline::error_body`), and that run's imports come out of the images
/// the first one has just written.  What is printed must not depend on
/// whether they were there before: a module of the primitive library with a
/// `DISPLAY` pragma (`Agda.Builtin.FromNat`), scope-checked by the first run
/// only, used to make the second run's printer refuse, so the first run of a
/// build on such a file printed the bare tag and every later one the body.
#[test]
fn an_error_body_is_the_same_before_and_after_the_imports_have_images() {
    let lib = Lib::new("error-body");
    std::fs::write(
        lib.dir.join("src").join("RaceBad.agda"),
        "\
module RaceBad where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.FromNat

bad : suc zero ≡ zero
bad = refl
",
    )
    .expect("source");
    let cache = lib.cache("error-body");
    let (cold, _) = lib.run(&cache, "RaceBad");
    let (warm, trace) = lib.run(&cache, "RaceBad");
    assert_eq!(cold.code, 42, "{cold:?}");
    assert!(
        trace.iter().any(|l| l.starts_with("Agda.Builtin.FromNat: loaded from ")),
        "the second run did not use the images: {trace:?}"
    );
    assert!(warm.stdout.lines().count() > 1, "no body was rendered: {warm:?}");
    assert_eq!(cold, warm);
}
