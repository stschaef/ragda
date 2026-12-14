#![forbid(unsafe_code)]
//! End-to-end checks on the `.agdai` path: that a second run of `ragda` on an
//! unchanged file answers out of the interface, and — the part that matters —
//! that it refuses to on every occasion it should.
//!
//! The unit tests in `agda_tc::serialise` check the *format*: what a decoder
//! does with bytes it did not write.  These check the *policy*: what the
//! binary does with a file that decodes perfectly well but describes a
//! different world.  The two failure modes are unrelated and the second one is
//! the one that ends in a wrong accept.
//!
//! Every test here is a refusal test except the first two.  That ratio is
//! deliberate: an interface cache is an optimisation whose only interesting
//! property is that it never answers `Ok` for a module that would not check.

use std::path::{Path, PathBuf};
use std::process::Command;

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

/// A module with no function clauses, which is what this build's serialiser
/// can currently represent: `funCompiled` and patterned clauses are refused at
/// *encode* time (see `agda_tc::serialise::defs`), so a module with a defined
/// function gets no interface at all.  That refusal is the honest direction —
/// nothing is written that cannot be read back — and it is why this fixture is
/// data declarations rather than something more interesting.
const DATA_ONLY: &str = "\
module Iface where

data Bool : Set where
  true  : Bool
  false : Bool

data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat
";

struct Scratch {
    dir: PathBuf,
}

impl Scratch {
    fn new(tag: &str) -> Scratch {
        // Cargo's per-package test directory, not `std::env::temp_dir()`:
        // every run searches the file's ancestors for an `.agda-lib`
        // (`findProjectRoot`), which lists each one, and a shared `/tmp`
        // holding tens of thousands of entries made each of the ~100 runs
        // of `a_corrupt_interface_…` spend 0.1-0.3 s in `getdents64`.
        let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "ragda-iface-{}-{}-{}",
            std::process::id(),
            tag,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.subsec_nanos())
                .unwrap_or(0)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        Scratch { dir }
    }

    fn write(&self, name: &str, contents: &str) -> PathBuf {
        let p = self.dir.join(name);
        std::fs::write(&p, contents).expect("temp file");
        p
    }

    /// Run `ragda -v1` and return `(exit code, the import.iface trace lines)`.
    fn run(&self, args: &[&str]) -> (i32, Vec<String>) {
        self.run_env(args, &[])
    }

    /// [`Scratch::run`], with extra environment variables.
    fn run_env(&self, args: &[&str], env: &[(&str, &str)]) -> (i32, Vec<String>) {
        let mut cmd = Command::new(RAGDA);
        cmd.arg("-v1").args(args).current_dir(&self.dir);
        // Every interface, the imports' included, inside the scratch directory
        // rather than next to the shipped primitive library.
        cmd.env("RAGDA_IFACE_DIR", self.dir.join("_build"));
        for (k, v) in env {
            cmd.env(k, v);
        }
        let out = cmd
            .output()
            .expect("the binary under test should be runnable");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let lines = text
            .lines()
            .filter(|l| l.contains("import.iface:"))
            .map(|l| {
                l.split("import.iface:")
                    .nth(1)
                    .unwrap_or_default()
                    .trim()
                    .to_owned()
            })
            .collect();
        (out.status.code().expect("not killed by a signal"), lines)
    }

    /// The one interface file this scratch directory holds.
    fn the_agdai(&self) -> PathBuf {
        fn walk(d: &Path, out: &mut Vec<PathBuf>) {
            if let Ok(rd) = std::fs::read_dir(d) {
                for e in rd.flatten() {
                    let p = e.path();
                    if p.is_dir() {
                        walk(&p, out);
                    } else if p.extension().is_some_and(|x| x == "agdai")
                        // The implicit `Agda.Primitive` and (since
                        // `importPrimitiveModules`) `Agda.Primitive.Cubical`
                        // images are not the ones these tests are about.
                        && !p.file_name().is_some_and(|n| {
                            let n = n.to_string_lossy();
                            n.starts_with("Primitive-")
                                || n.starts_with("Cubical-")
                                // Nor is the image importers of this module
                                // install (`crate::iface::import_path_for`):
                                // these tests are about the module's answer.
                                || n.ends_with(".import.agdai")
                        }) {
                        out.push(p);
                    }
                }
            }
        }
        let mut found = Vec::new();
        walk(&self.dir, &mut found);
        assert_eq!(found.len(), 1, "expected exactly one .agdai, found {found:?}");
        found.pop().unwrap()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Whether the run wrote an interface for **the file it was given**.  An
/// image written for one of its imports (`wrote … for import M`) is not that:
/// a rejected module's certified imports are written all the same.
fn wrote(lines: &[String]) -> bool {
    lines
        .iter()
        .any(|l| l.starts_with("wrote ") && !l.contains(" for import "))
}

fn loaded(lines: &[String]) -> bool {
    lines.iter().any(|l| l.starts_with("loaded "))
}

/* -------------------------------------------------------------------------- */
/* The happy path                                                             */
/* -------------------------------------------------------------------------- */

#[test]
fn a_cold_check_writes_an_interface_and_a_warm_one_reads_it() {
    // The milestone: before this, nothing in the project had ever written or
    // read an `.agdai`, so the warm re-check benchmark could not be run at all.
    let s = Scratch::new("roundtrip");
    s.write("Iface.agda", DATA_ONLY);

    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0, "the fixture must certify: {lines:?}");
    assert!(lines.iter().any(|l| l == "no interface file"), "{lines:?}");
    assert!(wrote(&lines), "nothing was written: {lines:?}");

    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(loaded(&lines), "the interface was not used: {lines:?}");
    assert!(!wrote(&lines), "a warm run rewrote the interface: {lines:?}");
}

/// `toIFile`: the interfaces of a project's modules, in whatever directory
/// under its root, go to one `_build` beside its `.agda-lib`, and a second
/// run reads them from there.
#[test]
fn a_project_keeps_its_interfaces_in_one_build_directory_at_its_root() {
    let s = Scratch::new("project-root");
    std::fs::create_dir_all(s.dir.join("src/Sub")).expect("temp dir");
    s.write("p.agda-lib", "name: p\ninclude: src\n");
    s.write("src/Sub/B.agda", "module Sub.B where\n\ndata N : Set where\n  z : N\n");
    s.write("src/A.agda", "module A where\n\nopen import Sub.B\n\ndata M : Set where\n  m : N -> M\n");
    // Empty is unset: the default location.
    let unset = [("RAGDA_IFACE_DIR", "")];

    let (code, lines) = s.run_env(&["src/A.agda"], &unset);
    assert_eq!(code, 0, "the fixture must certify: {lines:?}");
    assert!(wrote(&lines), "nothing was written: {lines:?}");
    assert!(s.dir.join("_build").is_dir(), "no _build at the project root");
    for d in ["src/_build", "src/Sub/_build"] {
        assert!(!s.dir.join(d).exists(), "an interface went to {d}");
    }

    let (code, lines) = s.run_env(&["src/A.agda"], &unset);
    assert_eq!(code, 0);
    assert!(loaded(&lines), "the interface was not used: {lines:?}");
}

#[test]
fn the_warm_run_reports_the_original_checks_post_passes() {
    // A warm run has not run a single post-pass, so the only honest thing it
    // can print is what the cold run recorded — verbatim, and marked as such.
    let s = Scratch::new("rows");
    s.write("Iface.agda", DATA_ONLY);
    assert_eq!(s.run(&["Iface.agda"]).0, 0);

    let out = Command::new(RAGDA)
        .arg("-v1")
        .arg("Iface.agda")
        .current_dir(&s.dir)
        .env("RAGDA_IFACE_DIR", s.dir.join("_build"))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stderr).into_owned()
        + &String::from_utf8_lossy(&out.stdout);
    let rows: Vec<&str> = text
        .lines()
        .filter(|l| l.contains("post-pass"))
        .collect();
    assert_eq!(rows.len(), 6, "six post-passes, one row each: {rows:?}");
    assert!(
        rows.iter().all(|r| r.ends_with("(from the interface)")),
        "a warm run claimed to have run a post-pass: {rows:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* Refusals                                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn a_changed_source_is_not_answered_from_the_interface() {
    let s = Scratch::new("source");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));

    s.write("Iface.agda", &format!("{DATA_ONLY}\n-- and a comment\n"));
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(
        lines.iter().any(|l| l == "the source has changed"),
        "{lines:?}"
    );
    assert!(!loaded(&lines), "a stale interface was used: {lines:?}");
}

#[test]
fn a_different_option_set_is_not_answered_from_the_interface() {
    // Upstream hashes the options into the interface for exactly this reason.
    // `--prop` changes what `Set` and `Prop` mean, so an interface written
    // without it says nothing about a run with it.
    let s = Scratch::new("options");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));

    let (code, lines) = s.run(&["--prop", "Iface.agda"]);
    assert_eq!(code, 0);
    assert!(
        lines
            .iter()
            .any(|l| l.contains("the options, the dialect or the binary have changed")),
        "{lines:?}"
    );
    assert!(!loaded(&lines), "{lines:?}");
}

#[test]
fn a_flag_this_build_refuses_is_refused_warm_as_cold() {
    // `--trace-imports` is not part of what makes an interface current, so
    // an interface written without it is current for a run with it.  The run
    // with it must still meet the same refusal: the answer cannot depend on
    // whether a cache happened to be there.
    let s = Scratch::new("refused-flag");
    s.write("Iface.agda", DATA_ONLY);
    let cold = plain(&s, &["--trace-imports", "Iface.agda"]);
    assert_eq!(cold.0, Some(86), "the cold run must refuse: {cold:?}");

    assert!(wrote(&s.run(&["Iface.agda"]).1), "the plain run must write an interface");
    let warm = plain(&s, &["--trace-imports", "Iface.agda"]);
    assert_eq!(warm, cold, "a current interface changed the answer");
    // And the interface is still there to be used by a run that may use it.
    assert!(loaded(&s.run(&["Iface.agda"]).1));
}

#[test]
fn ignore_interfaces_stops_both_reading_and_writing() {
    // `scripts/score.sh` passes this flag on every one of the 3852 corpus
    // cases.  If it did not also stop *writing*, a scored sweep would leave a
    // `_build` tree inside the reference checkout.  See the deviation note in
    // `agda_cli::iface`: upstream writes anyway.
    let s = Scratch::new("ignore");
    s.write("Iface.agda", DATA_ONLY);

    let (code, lines) = s.run(&["--ignore-interfaces", "Iface.agda"]);
    assert_eq!(code, 0);
    assert!(!wrote(&lines), "{lines:?}");
    assert!(!loaded(&lines), "{lines:?}");
    let mut found = Vec::new();
    if let Ok(rd) = std::fs::read_dir(&s.dir) {
        for e in rd.flatten() {
            found.push(e.file_name().to_string_lossy().into_owned());
        }
    }
    assert_eq!(found, vec!["Iface.agda".to_owned()], "a _build tree appeared");
}

#[test]
fn a_truncated_interface_is_refused_at_every_length() {
    // The format's own truncation tests are per-decoder; this is the same
    // property through the process, which is where a panic would become an
    // exit code nobody expects.  Every prefix, not a sample.
    let s = Scratch::new("truncate");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    let iface = s.the_agdai();
    let good = std::fs::read(&iface).unwrap();
    assert!(good.len() > 500);

    // Every length is too slow through a process; a stride covers the
    // interesting boundaries (prefix, directory, each section start) without
    // 2800 process spawns.  The byte-exact version is
    // `serialise::tests::truncation_at_every_offset_is_refused_and_never_panics`.
    for cut in (0..good.len()).step_by(97).chain([
        0,
        1,
        8,
        16,
        23,
        24,
        good.len() - 1,
    ]) {
        std::fs::write(&iface, &good[..cut]).unwrap();
        let (code, lines) = s.run(&["Iface.agda"]);
        assert_eq!(
            code, 0,
            "a {cut}-byte interface changed the verdict: {lines:?}"
        );
        assert!(
            !loaded(&lines),
            "a {cut}-byte interface was believed: {lines:?}"
        );
    }
}

#[test]
fn a_corrupt_interface_is_refused_rather_than_believed_or_fatal() {
    // One byte of every 64 flipped, one run each.  The image's checksums make
    // almost all of these `could not be used`; what is asserted is only that
    // none of them is *believed* and none of them changes the exit code.
    let s = Scratch::new("corrupt");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    let iface = s.the_agdai();
    let good = std::fs::read(&iface).unwrap();

    for i in (0..good.len()).step_by(64) {
        let mut bad = good.clone();
        bad[i] ^= 0xff;
        std::fs::write(&iface, &bad).unwrap();
        let (code, lines) = s.run(&["Iface.agda"]);
        assert_eq!(code, 0, "byte {i}: the verdict changed: {lines:?}");
        assert!(!loaded(&lines), "byte {i}: a corrupt image was believed");
        // It was refused, so the run re-checked and rewrote it; restore the
        // corruption for the next iteration by rewriting from `good`.
        let _ = std::fs::write(&iface, &good);
    }
}

#[test]
fn a_prefix_whose_full_hash_contradicts_the_cone_is_refused() {
    // `serialise::prefix`'s invariants section says `full_hash` in the prefix
    // equals `hash::full_hash(source_hash, imported module hashes)` of the
    // interface in the body, and that "a file where they disagree is corrupt
    // and must be rejected".  Nothing rejected one until `iface::load` grew
    // condition 6, so this is that condition's test.
    //
    // Note *which* bytes are touched: the prefix is the one part of the file
    // that carries no checksum -- it is what a checksum would have to be read
    // before -- so a mutation here is invisible to the header's checksum table
    // and to `pass_the_gates`.  Without condition 6 the only thing standing
    // between a wrong `full_hash` and a load was that nothing read it.
    let s = Scratch::new("fullhash");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    // The write is believed on the next run; that is the control.
    assert!(loaded(&s.run(&["Iface.agda"]).1), "the fixture must load warm");

    let iface = s.the_agdai();
    let good = std::fs::read(&iface).unwrap();
    let mut bad = good.clone();
    // `full_hash` is bytes 8..16 of the 24-byte prefix; `source_hash` is 0..8
    // and must stay right, or this would be testing condition 4 instead.
    bad[8] ^= 0x01;
    std::fs::write(&iface, &bad).unwrap();
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0, "the verdict changed: {lines:?}");
    assert!(!loaded(&lines), "a prefix that lies about its cone was believed");
    assert!(
        lines.iter().any(|l| l.contains("iFullHash")),
        "refused for the wrong reason: {lines:?}"
    );
}

#[test]
fn the_sixteen_byte_probe_decides_a_changed_source_without_the_body() {
    // Condition 4's cheap half.  `driver::probe` reads sixteen bytes, and a
    // source-hash mismatch there is final -- so an image whose *body* is
    // nothing but zeroes, but whose first eight bytes disagree with the
    // current source, must be refused as `the source has changed` and not as
    // `could not be used`.  If the body were consulted first the reason would
    // be the other one, and the fast path would not be on.
    let s = Scratch::new("probe16");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    let iface = s.the_agdai();
    let good = std::fs::read(&iface).unwrap();

    let mut bad = vec![0u8; good.len()];
    bad[..8].copy_from_slice(&good[..8]);
    bad[0] ^= 0xff; // a source hash that cannot be this file's
    std::fs::write(&iface, &bad).unwrap();
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(!loaded(&lines));
    assert!(
        lines.iter().any(|l| l == "the source has changed"),
        "the 16-byte probe did not decide it: {lines:?}"
    );

    // And the complement: a file too short for the probe is refused there too,
    // rather than reaching `Image::parse` and being reported as a bad section.
    std::fs::write(&iface, &good[..8]).unwrap();
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(!loaded(&lines));
    assert!(
        lines.iter().any(|l| l.contains("shorter than the prefix")),
        "a file shorter than the probe was not caught by it: {lines:?}"
    );
}

#[test]
fn an_interface_for_a_different_format_generation_is_ignored() {
    // Two builds of different format generations must not read each other's
    // files.  The cheapest guarantee is that they are not in the same
    // directory — the cache path carries the format id — so an image from
    // another generation is simply not found.
    let s = Scratch::new("generation");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    let iface = s.the_agdai();
    let dir = iface.parent().unwrap();
    assert!(
        dir.file_name()
            .unwrap()
            .to_string_lossy()
            .starts_with("ragda-"),
        "{dir:?} is not keyed by the format generation"
    );

    // Move it to a neighbouring generation's directory and the run must not
    // find it.
    let other = dir.parent().unwrap().join("ragda-deadbeef");
    std::fs::create_dir_all(&other).unwrap();
    std::fs::rename(&iface, other.join("Iface.agdai")).unwrap();
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(
        lines.iter().any(|l| l == "no interface file"),
        "another generation's interface was found: {lines:?}"
    );
}

/// A module that produces a *rendered* warning block.
///
/// `hiding (B)` where `B` was never in scope is `ModuleDoesntExport`, which is in
/// `usual_warnings()` and therefore survives `crate::warnings::on_success`'s
/// filter.  That distinction is exactly what the previous version of this test
/// got wrong: its fixture was `_&&_` with no fixity declaration, which is
/// `UnknownFixityInMixfixDecl` -- a scope warning that `on_success` filters
/// out because it is in no enabled set, so nothing was ever printed and the
/// test compared two empty strings.  `test/Succeed/ModuleDoesntExport.agda` is the
/// upstream case this mirrors, and it is one of the 11 measured divergences.
const WARNS: &str = "module Iface where\n\
                     \n\
                     module M where\n\
                     \x20 A : Set₁\n\
                     \x20 A = Set\n\
                     \n\
                     open M using (A) hiding (B)\n";

#[test]
fn a_module_with_warnings_says_the_same_thing_warm_as_cold() {
    // The interface records `iWarnings` in a `WARNINGS` section, and this is
    // what says the warm path replays it.
    //
    // It used to assert the same equality on the grounds that the two runs
    // were *both silent* -- "this build renders no warning" -- with a vacuity
    // guard that asked `--dump-ast` whether the fixture produced a scope
    // warning.  It did, and `on_success` then filtered it out, so the guard
    // passed and the test still compared "" with "".  Measured over the 142
    // `test/Succeed` modules that get an interface, 11 printed a warning block
    // cold and nothing warm while this test was green.
    //
    // So the guard here is on the *output*, not on the AST dump: the cold run
    // must print something, or there is nothing to replay and nothing proved.
    let s = Scratch::new("warnings");
    s.write("Iface.agda", WARNS);

    let plain = |s: &Scratch| {
        let out = Command::new(RAGDA)
            // -v0: no `Checking M (file).` progress lines, which a warm run
            // does not print (the module is not checked).
            .args(["-v0", "Iface.agda"])
            .current_dir(&s.dir)
            .env("RAGDA_IFACE_DIR", s.dir.join("_build"))
            .output()
            .unwrap();
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    let cold = plain(&s);
    assert_eq!(cold.0, Some(0), "the fixture must still be accepted");
    assert!(
        cold.1.contains("ModuleDoesntExport"),
        "the fixture prints no warning, so this test is vacuous:\n{:?}",
        cold
    );

    assert!(wrote(&s.run(&["Iface.agda"]).1) || loaded(&s.run(&["Iface.agda"]).1));
    let warm = plain(&s);
    assert!(loaded(&s.run(&["Iface.agda"]).1), "the warm path was not taken");
    assert_eq!(cold, warm, "a warm run said something different from a cold one");
}

#[test]
fn a_warning_replayed_from_the_interface_is_the_cold_runs_own_bytes() {
    // The stronger half: not merely that warm and cold agree, but that the
    // agreement comes from the image rather than from the warm path
    // re-deriving the text.  If the section is removed from the file, the
    // module must stop loading warm -- `check_checksums` rejects a table entry
    // whose section is gone -- rather than printing a re-rendered warning or
    // no warning at all.
    let s = Scratch::new("warnbytes");
    s.write("Iface.agda", WARNS);
    assert!(wrote(&s.run(&["Iface.agda"]).1));

    let iface = s.the_agdai();
    let good = std::fs::read(&iface).unwrap();
    // The report is ASCII and appears verbatim in the image; nothing else in
    // an interface spells this.
    let needle = b"ModuleDoesntExport";
    let at = good
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("the rendered warning is not in the image at all");

    // Flip a byte of the rendered text without touching the checksum table.
    let mut bad = good.clone();
    bad[at] = b'X';
    std::fs::write(&iface, &bad).unwrap();
    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0, "the verdict changed: {lines:?}");
    assert!(
        !loaded(&lines),
        "a warning report the checksum table disowns was printed: {lines:?}"
    );
}

#[test]
fn a_module_that_appears_on_the_include_path_invalidates_the_interface() {
    // The half of the cone check that is easy to forget: a module the writing
    // run looked for and did *not* find is part of what the file was checked
    // against.  The live case is `Agda.Primitive` — `importPrimitives` probes
    // for it on every file and synthesises the sorts when it is absent, so a
    // module checked without it is not the module you get once the real one is
    // on the include path.  Nothing else in the image can notice: a load that
    // never happened has no hash.
    let s = Scratch::new("appeared");
    s.write("Iface.agda", "module Iface where\nopen import Absent\n");
    // That import is blameable, so it is a verdict and not an interface.
    let (code, _) = s.run(&["Iface.agda"]);
    assert_ne!(code, 0, "a missing import must not be accepted");

    // The real case: a module with no imports at all still records
    // `Agda.Primitive` as unresolved, because the scope checker probed for it.
    //
    // The primitive library is on every include path now (as it is for an
    // installed `agda`), so its absence is modelled with an `Agda_datadir`
    // that holds nothing, which is also how `agda` behaves under one.
    let s = Scratch::new("primitive");
    let nodata = s.dir.join("no-datadir");
    let nodata = nodata.to_str().unwrap().to_owned();
    let env = [("Agda_datadir", nodata.as_str())];
    // No sort is mentioned: without the primitive library no `BUILTIN TYPE`
    // is bound, so `sortKit` fails on the first `Set` (`Monad/Builtin.hs:606`)
    // and the synthesised `Set` is not a universe.  The probe for
    // `Agda.Primitive` still happens, which is all this test needs.
    s.write("Iface.agda", "module Iface where\n\nmodule M where\n");
    let (_, lines) = s.run_env(&["Iface.agda"], &env);
    assert!(wrote(&lines), "{lines:?}");
    let (_, lines) = s.run_env(&["Iface.agda"], &env);
    assert!(loaded(&lines), "{lines:?}");

    // Now put an `Agda/Primitive.agda` where the resolver will find it. The
    // source has not changed and neither have the options, so *only* the
    // unresolved-name check can catch this.
    std::fs::create_dir_all(s.dir.join("Agda")).unwrap();
    s.write("Agda/Primitive.agda", "module Agda.Primitive where\n");
    let (_, lines) = s.run_env(&["Iface.agda"], &env);
    assert!(
        !loaded(&lines),
        "a newly resolvable module did not invalidate the interface: {lines:?}"
    );
    assert!(
        lines
            .iter()
            .any(|l| l.contains("did not resolve") && l.contains("and does now")),
        "{lines:?}"
    );
}

#[test]
fn an_upstream_agdai_is_not_mistaken_for_ours() {
    // Upstream's `currentInterfaceVersion` is a decimal date stamp bounded by
    // `99991231 * 10 + 9`; ours is above that forever.  A `_build` directory
    // shared between the two implementations must not silently mix them.
    let s = Scratch::new("upstream");
    s.write("Iface.agda", DATA_ONLY);
    assert!(wrote(&s.run(&["Iface.agda"]).1));
    let iface = s.the_agdai();

    let mut bytes = std::fs::read(&iface).unwrap();
    // Two hashes, then upstream's version word at offset 16.
    bytes[16..24].copy_from_slice(&(20_260_829u64 * 10).to_le_bytes());
    std::fs::write(&iface, &bytes).unwrap();

    let (code, lines) = s.run(&["Iface.agda"]);
    assert_eq!(code, 0);
    assert!(!loaded(&lines), "an upstream interface was read: {lines:?}");
}

/// A **dependency project's** `.agda-lib` `flags:` is part of what a file was
/// checked against, and no file the cone record hashes contains it.
///
/// The window this closes: `Iface` lives in project `main` and imports `Dep`,
/// which lives in project `dep`.  Editing `dep/dep.agda-lib` changes the
/// options `Dep` is checked under and touches no `.agda` file at all, so
/// neither the option fingerprint (which is `Iface`'s own options) nor the
/// cone's source hashes could notice it.  `crate::imports::Imported`'s
/// staleness hash folds in `crate::libraries::library_flags_digest`, which is
/// what this test pins; before it, the third run below said `loaded`.
#[test]
fn a_dependency_librarys_flags_change_invalidates_the_interface() {
    let s = Scratch::new("deplibflags");
    std::fs::create_dir_all(s.dir.join("main/src")).unwrap();
    std::fs::create_dir_all(s.dir.join("dep/src")).unwrap();
    s.write("main/main.agda-lib", "name: main\ninclude: src\n");
    s.write("dep/dep.agda-lib", "name: dep\ninclude: src\n");
    s.write(
        "dep/src/Dep.agda",
        "module Dep where\n\ndata Bool : Set where\n  true  : Bool\n  false : Bool\n",
    );
    s.write("main/src/Iface.agda", "module Iface where\n\nopen import Dep\n");

    let args = ["-i", "main/src", "-i", "dep/src", "main/src/Iface.agda"];
    let (code, lines) = s.run(&args);
    assert_eq!(code, 0, "the fixture must certify: {lines:?}");
    assert!(wrote(&lines), "nothing was written: {lines:?}");

    let (_, lines) = s.run(&args);
    assert!(loaded(&lines), "the warm run did not load: {lines:?}");

    // No `.agda` file is touched.  Only the dependency's library changes.
    s.write("dep/dep.agda-lib", "name: dep\ninclude: src\nflags: --safe\n");
    let (_, lines) = s.run(&args);
    assert!(
        !loaded(&lines),
        "a dependency library's flags: changed and the interface was still \
         believed: {lines:?}"
    );
    assert!(
        lines.iter().any(|l| l.contains("Dep has changed")),
        "{lines:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* Operators and mixfix notation                                              */
/* -------------------------------------------------------------------------- */

/// Infix (with two precedences and associativity), prefix, postfix, mixfix and
/// a `syntax` declaration, all exported for [`OPS_USE`] to use.
const OPS_LIB: &str = r"module OpsLib where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
infix 4 _≡_

data Bool : Set where
  true false : Bool

data N : Set where
  zero : N
  suc  : N → N

_+_ : N → N → N
zero  + m = m
suc n + m = suc (n + m)
infixl 6 _+_

_*_ : N → N → N
zero  * m = zero
suc n * m = m + n * m
infixl 7 _*_

-_ : N → N
- zero = suc zero
- suc n = zero
infix 8 -_

_! : N → N
zero ! = suc zero
suc n ! = suc n * n !
infix 9 _!

if_then_else_ : {A : Set} → Bool → A → A → A
if true  then x else y = x
if false then x else y = y
infix 0 if_then_else_

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public
infixr 4 _,_

Σ-syntax : (A : Set) → (A → Set) → Set
Σ-syntax = Σ
syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B
infix 2 Σ-syntax
";

/// Uses every operator of [`OPS_LIB`], an operator section of each side, the
/// imported `syntax`, and a `syntax` of its own, so that this module's
/// interface carries notation on its own names and on imported ones.  Every
/// equation is `refl` only under the intended parse.
const OPS_USE: &str = r"module OpsUse where

open import OpsLib

one two three : N
one   = suc zero
two   = suc one
three = suc two

infix-prec : one + two * three ≡ suc (suc (suc (suc (suc (suc (suc zero))))))
infix-prec = refl

left-assoc : three + one * two + one ≡ (three + (one * two)) + one
left-assoc = refl

postfix-binds-tighter : two * three ! ≡ two * (three !)
postfix-binds-tighter = refl

prefix : - zero + two ≡ three
prefix = refl

mixfix : (if true then one else two) + one ≡ two
mixfix = refl

section : N → N
section = _+ two

section-ok : section one ≡ three
section-ok = refl

left-section : (two *_) three ≡ suc (suc (suc three))
left-section = refl

Pair : Set
Pair = Σ[ n ∈ N ] (n ≡ two)

pair : Pair
pair = two , refl

pair-fst : fst pair ≡ two
pair-fst = refl

twice : (N → N) → N → N
twice f n = f (f n)
syntax twice (λ x → e) n = twice[ x ↦ e ] n

twice-ok : twice[ k ↦ k + one ] one ≡ three
twice-ok = refl
";

/// `(exit code, stdout, stderr)` of a plain run, without `-v`.
fn plain(s: &Scratch, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(RAGDA)
        // -v0: see the note in `a_module_with_warnings_says_the_same_thing_warm_as_cold`.
        .arg("-v0")
        .args(args)
        .current_dir(&s.dir)
        .env("RAGDA_IFACE_DIR", s.dir.join("_build"))
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn a_module_using_imported_operators_and_syntax_is_answered_warm_as_cold() {
    // Before `Fixity'`'s notation was serialised, encoding `OpsUse` refused
    // ("the interface format cannot represent mixfix notation on a serialised
    // name yet"), so nothing was written and every run was cold.
    let s = Scratch::new("mixfix");
    s.write("OpsLib.agda", OPS_LIB);
    s.write("OpsUse.agda", OPS_USE);

    let cold = plain(&s, &["--ignore-interfaces", "OpsUse.agda"]);
    assert_eq!(cold.0, Some(0), "the fixture must be accepted cold: {cold:?}");

    let (code, lines) = s.run(&["OpsUse.agda"]);
    assert_eq!(code, 0, "{lines:?}");
    assert!(wrote(&lines), "no interface was written: {lines:?}");

    let (code, lines) = s.run(&["OpsUse.agda"]);
    assert_eq!(code, 0, "{lines:?}");
    assert!(loaded(&lines), "the warm path was not taken: {lines:?}");

    let warm = plain(&s, &["OpsUse.agda"]);
    assert_eq!(cold, warm, "a warm run said something different from a cold one");
}

#[test]
fn a_misparsed_operator_equation_is_rejected_and_never_cached() {
    // The `refl` equations above are only evidence about the parse if a wrong
    // parse is *rejected*: `(two * three) !` is 720, `two * (three !)` is 12.
    let s = Scratch::new("mixfixrej");
    s.write("OpsLib.agda", OPS_LIB);
    s.write(
        "OpsUse.agda",
        &OPS_USE.replace(
            "two * three ! ≡ two * (three !)",
            "two * three ! ≡ (two * three) !",
        ),
    );
    let (code, lines) = s.run(&["OpsUse.agda"]);
    assert_ne!(code, 0, "a wrong parse was accepted: {lines:?}");
    assert!(!wrote(&lines), "a rejected module got an interface: {lines:?}");
}

#[test]
fn changing_an_imported_operators_fixity_invalidates_the_importers_interface() {
    // The importer's parse depends on `OpsLib`'s fixities.  Lowering `_*_`
    // below `_+_` makes `infix-prec` false (it now reads `(one + two) * three`),
    // so a warm answer here would be a wrong accept.
    let s = Scratch::new("mixfixstale");
    s.write("OpsLib.agda", OPS_LIB);
    s.write("OpsUse.agda", OPS_USE);
    assert!(wrote(&s.run(&["OpsUse.agda"]).1));
    assert!(loaded(&s.run(&["OpsUse.agda"]).1));

    s.write("OpsLib.agda", &OPS_LIB.replace("infixl 7 _*_", "infixl 5 _*_"));
    let (code, lines) = s.run(&["OpsUse.agda"]);
    assert!(!loaded(&lines), "a stale parse was answered warm: {lines:?}");
    assert_ne!(code, 0, "the misparsed module was accepted: {lines:?}");
}

/* -------------------------------------------------------------------------- */
/* Imported modules answered out of their interfaces                          */
/* -------------------------------------------------------------------------- */

/// `ragda -v1 <args>` with the interface cache inside the scratch directory,
/// so nothing is written next to the shipped primitive library.  Returns the
/// exit code, stdout, stderr without the `-v` trace, and the trace's
/// `import.iface:` lines.
fn cached(s: &Scratch, args: &[&str]) -> (i32, String, String, Vec<String>) {
    let out = Command::new(RAGDA)
        .arg("-v1")
        .args(args)
        .current_dir(&s.dir)
        .env("RAGDA_IFACE_DIR", s.dir.join("cache"))
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    let trace = err
        .lines()
        .filter_map(|l| l.split("import.iface: ").nth(1).map(str::to_owned))
        .collect();
    // An exit-86 line is this build's own diagnostic, and its counts
    // (definition slots filled, metavariables made) describe how the cone was
    // obtained, not the program; they are masked, as
    // `scripts/iface-import-parity.sh` masks them.  Everything else is kept.
    let rest: String = err
        .lines()
        .filter(|l| !l.starts_with("ragda: -v: "))
        .map(|l| {
            if l.starts_with("ragda: unimplemented:") {
                let masked: String = l
                    .chars()
                    .map(|c| if c.is_ascii_digit() { 'N' } else { c })
                    .collect();
                format!("{masked}\n")
            } else {
                format!("{l}\n")
            }
        })
        .collect();
    // `chaseMsg`'s `Checking M (file).` lines (verbosity 1, which the `-v1`
    // above asks for) are progress, not verdict: a module answered from its
    // interface is not checked and does not say so, in `agda` as here.  They
    // are dropped, as `scripts/iface-import-parity.sh` drops them.
    let stdout: String = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !(l.trim_start().starts_with("Checking ") && l.ends_with(").")))
        .map(|l| format!("{l}\n"))
        .collect();
    (
        out.status.code().expect("not killed by a signal"),
        stdout,
        rest,
        trace,
    )
}

/// Did the run answer import `m` out of its interface?
fn imported_from_iface(trace: &[String], m: &str) -> bool {
    trace.iter().any(|l| l.starts_with(&format!("{m}: loaded from ")))
}

/// Make the file on the command line different, so that its own interface
/// does not answer and the run checks it again over its imports.
fn touch_main(s: &Scratch, name: &str, body: &str, n: usize) {
    s.write(name, &format!("{body}\n-- edit {n}\n"));
}

const LIB: &str = "\
module Lib where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

module M (k : Nat) where
  addk : Nat → Nat
  addk n = n + k
";

const USE: &str = "\
module Use where
open import Lib

x : double 2 ≡ 4
x = refl

module N = M 3

y : N.addk 1 ≡ 4
y = refl
";

#[test]
fn an_import_answered_out_of_its_interface_says_what_checking_it_says() {
    let s = Scratch::new("imp-parity");
    s.write("Lib.agda", LIB);
    s.write("Use.agda", USE);
    let cold = cached(&s, &["--ignore-interfaces", "Use.agda"]);
    assert_eq!(cold.0, 0, "the fixture must be accepted cold: {cold:?}");
    let write = cached(&s, &["Use.agda"]);
    assert_eq!((write.0, &write.1, &write.2), (cold.0, &cold.1, &cold.2));
    assert!(
        write.3.iter().any(|l| l.contains(" for import Lib ")),
        "no interface was written for the import: {:?}",
        write.3
    );
    touch_main(&s, "Use.agda", USE, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert!(imported_from_iface(&warm.3, "Lib"), "{:?}", warm.3);
    assert!(imported_from_iface(&warm.3, "Agda.Builtin.Nat"), "{:?}", warm.3);
    assert_eq!((warm.0, &warm.1, &warm.2), (cold.0, &cold.1, &cold.2));
}

/// A literate module checked on its own command line writes an import image
/// its importer believes.  The source hash is the raw file's on both sides
/// (`iSourceHash` is `hashText` of `srcText`, the file as read); when the
/// importer hashed the illiterated text instead, every such image was
/// "changed" and the importer re-checked the module from source.
#[test]
fn a_literate_module_checked_on_its_own_answers_its_importer() {
    let s = Scratch::new("lit-import");
    let lib = format!("# Lib\n\nSome prose.\n\n```agda\n{LIB}```\n");
    s.write("Lib.lagda.md", &lib);
    s.write("Use.agda", USE);
    let own = cached(&s, &["Lib.lagda.md"]);
    assert_eq!(own.0, 0, "the literate module must be accepted: {own:?}");
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!(warm.0, 0, "{warm:?}");
    assert!(imported_from_iface(&warm.3, "Lib"), "{:?}", warm.3);
}

/// `instantiateFull' display` (`TypeChecking/Reduce.hs:1926`): the display
/// forms a module application makes (`addDisplayForms`) hold its arguments,
/// here `f`, which `Q`'s type leaves a metavariable that only `h`'s type
/// solves, after the application is checked.  Written uninstantiated, the
/// image named a metavariable and was not importable, so every importer
/// checked the module again (`Cubical.HITs.Pushout.KrausVonRaumer`'s
/// `module Bwd = ElimR P Q …`).
#[test]
fn a_module_application_with_a_later_solved_argument_is_importable() {
    const ALIB: &str = "\
module ALib where
open import Agda.Primitive
open import Agda.Builtin.Equality

variable
  ℓ ℓ' ℓ'' : Level
  A : Set ℓ
  B : Set ℓ'

data Po {A : Set ℓ} {B : Set ℓ'} (f : A → B) : Set (ℓ ⊔ ℓ') where
  inl : A → Po f
  inr : B → Po f

module M {f : A → B} {b₀ : B} (Q : ∀ b → inr {f = f} b₀ ≡ inr b → Set ℓ'') (r : Q b₀ refl) where
  g : Q b₀ refl
  g = r

h : (f : A → B) (b₀ : B) → refl {x = inr {f = f} b₀} ≡ refl
h f b₀ = N.g
  where
  Q : ∀ b → inr b₀ ≡ inr b → Set _
  Q b q = q ≡ q

  module N = M Q refl
";
    const AUSE: &str = "\
module AUse where
open import ALib
";
    let s = Scratch::new("app-display-meta");
    s.write("ALib.agda", ALIB);
    s.write("AUse.agda", AUSE);
    let cold = cached(&s, &["AUse.agda"]);
    assert_eq!(cold.0, 0, "the fixture must be accepted: {cold:?}");
    touch_main(&s, "AUse.agda", AUSE, 1);
    let warm = cached(&s, &["AUse.agda"]);
    assert_eq!(warm.0, 0, "{warm:?}");
    assert!(imported_from_iface(&warm.3, "ALib"), "{:?}", warm.3);
}

/// `iPartialDefs` (`Interaction/Imports.hs:1703`, merged at `:401`): an
/// imported module's `{-# NON_COVERING #-}` function is in the importer's
/// `getPartialDefs` whether the import was checked in this run or answered
/// out of its interface.
///
/// The reader that shows it is the coverage row: a signature holding a
/// partial function is certified **cancelled by pragma**, never **ran**.  No
/// exit code tells the two apart.  Leaving the `PARTIAL_DEFS` section out of
/// the image (or not merging it on install) makes the warm row say `ran`.
#[test]
fn an_imported_partial_definition_is_listed_warm_as_cold() {
    const PLIB: &str = "\
module PLib where
open import Agda.Builtin.Bool

{-# NON_COVERING #-}
f : Bool → Bool
f true = false
";
    const PUSE: &str = "\
module PUse where
open import Agda.Builtin.Bool
open import PLib

g : Bool → Bool
g x = f x
";
    fn coverage_row(s: &Scratch, args: &[&str]) -> (i32, String, Vec<String>) {
        let out = Command::new(RAGDA)
            .arg("-v1")
            .args(args)
            .current_dir(&s.dir)
            .env("RAGDA_IFACE_DIR", s.dir.join("cache"))
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let row = text
            .lines()
            .find(|l| l.contains("post-pass TypeChecking.Coverage"))
            .unwrap_or("")
            .to_owned();
        let trace = text
            .lines()
            .filter_map(|l| l.split("import.iface: ").nth(1).map(str::to_owned))
            .collect();
        (out.status.code().expect("not killed by a signal"), row, trace)
    }
    let s = Scratch::new("partial-defs");
    s.write("PLib.agda", PLIB);
    s.write("PUse.agda", PUSE);
    let cold = coverage_row(&s, &["--ignore-interfaces", "PUse.agda"]);
    assert_eq!(cold.0, 0, "{cold:?}");
    assert!(cold.1.contains("cancelled by pragma"), "cold: {:?}", cold.1);
    let write = coverage_row(&s, &["PUse.agda"]);
    assert_eq!(write.0, 0, "{write:?}");
    touch_main(&s, "PUse.agda", PUSE, 1);
    let warm = coverage_row(&s, &["PUse.agda"]);
    assert_eq!(warm.0, 0, "{warm:?}");
    assert!(imported_from_iface(&warm.2, "PLib"), "{:?}", warm.2);
    assert!(warm.1.contains("cancelled by pragma"), "warm: {:?}", warm.1);
}

#[test]
fn a_stale_import_is_checked_again_and_not_believed() {
    // `getStoredInterface`'s `checkSourceHashET`.  After the edit `double 2`
    // is 6, so `Use`'s `refl` is false: answering `Lib` out of its old image
    // would accept it.  Must-fail: without the source-hash test in
    // `FileImports::from_interface` this is exit 0.
    let s = Scratch::new("imp-stale");
    s.write("Lib.agda", LIB);
    s.write("Use.agda", USE);
    assert_eq!(cached(&s, &["Use.agda"]).0, 0);
    s.write(
        "Lib.agda",
        &LIB.replace(
            "double (suc n) = suc (suc (double n))",
            "double (suc n) = suc (suc (suc (double n)))",
        ),
    );
    touch_main(&s, "Use.agda", USE, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert_ne!(warm.0, 0, "a false equation was accepted over a stale import: {warm:?}");
    assert!(!imported_from_iface(&warm.3, "Lib"), "a stale import was believed: {:?}", warm.3);
    touch_main(&s, "Use.agda", USE, 2);
    let cold = cached(&s, &["--ignore-interfaces", "Use.agda"]);
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!((warm.0, &warm.1, &warm.2), (cold.0, &cold.1, &cold.2));
}

#[test]
fn a_rendered_error_body_reports_only_the_first_runs_import_decisions() {
    // A failing module whose `UnequalTerms` body is rendered is checked a
    // second time (`pipeline::error_body`).  That run's import decisions are
    // not this invocation's: after a stale `Lib` is re-checked, the second
    // run would load the image the first run has just written.  The `-v`
    // trace must say what the first run did, once.  Must-fail: without
    // `crate::without_trace` around the second run, the warm run below has
    // two `Lib: loaded from` lines and the stale run has one.
    let s = Scratch::new("imp-error-body");
    let bad = USE.replace("x : double 2 ≡ 4", "x : double 2 ≡ 5");
    s.write("Lib.agda", LIB);
    s.write("Use.agda", &bad);
    let cold = cached(&s, &["Use.agda"]);
    assert_eq!(cold.0, 42, "the fixture must be rejected: {cold:?}");
    touch_main(&s, "Use.agda", &bad, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!(warm.0, 42, "{warm:?}");
    let out = format!("{}{}", warm.1, warm.2);
    assert!(
        out.contains("when checking that the expression refl has type"),
        "the body was not rendered, so this test checks nothing: {warm:?}"
    );
    let loads = warm.3.iter().filter(|l| l.starts_with("Lib: loaded from ")).count();
    assert_eq!(loads, 1, "import decisions reported other than once: {:?}", warm.3);
    // Stale: the first run checks `Lib` again and writes a fresh image.
    s.write(
        "Lib.agda",
        &LIB.replace("double zero = zero", "double zero = zero\n-- edit"),
    );
    touch_main(&s, "Use.agda", &bad, 2);
    let stale = cached(&s, &["Use.agda"]);
    assert_eq!(stale.0, 42, "{stale:?}");
    assert!(!imported_from_iface(&stale.3, "Lib"), "a stale import was believed: {:?}", stale.3);
}

#[test]
fn an_import_whose_cone_holds_a_refusal_gets_no_interface_to_believe() {
    // `Bad` asks for `--erasure`, which is outside ragda's scope: refused
    // by decision, so this fixture does not expire when a port lands (it
    // was the `STATIC` pragma, and `--sized-types` before that).  Its check
    // is refused and every importer is exit 86.  `--erasure` is infective,
    // so agda itself rejects `Mid` and `Use` (`[InfectiveImport]`, exit 42);
    // the refused cone must still win over that and over any cache.  `Mid`
    // adds nothing refused of its own, but its cone holds `Bad`: no
    // interface may answer for it.  Must-fail: writing an image for a
    // refused module (dropping `m.refusal` from the writer's test in
    // `check_cone_writing`) makes the warm run answer from the cache
    // instead of exit 86.
    let s = Scratch::new("imp-refused");
    s.write(
        "Bad.agda",
        "{-# OPTIONS --erasure #-}\nmodule Bad where\nopen import Agda.Builtin.Nat public\n\n\
         idN : Nat → Nat\nidN n = n\n",
    );
    let mid = "module Mid where\nopen import Bad public\n\none : Nat\none = suc zero\n";
    let usem = "module Use where\nopen import Mid\n\nz : Nat\nz = one\n";
    s.write("Mid.agda", mid);
    s.write("Use.agda", usem);
    let cold = cached(&s, &["--ignore-interfaces", "Use.agda"]);
    assert_eq!(cold.0, 86, "the fixture must be refused cold: {cold:?}");
    let write = cached(&s, &["Use.agda"]);
    assert_eq!(write.0, 86);
    touch_main(&s, "Use.agda", usem, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!(warm.0, 86, "accepted over an uncertified cone: {warm:?}");
    assert!(!imported_from_iface(&warm.3, "Mid"), "{:?}", warm.3);
    for m in ["Bad", "Mid"] {
        assert!(
            !write.3.iter().any(|l| l.contains(&format!(" for import {m} ("))),
            "an uncertified module got an interface: {:?}",
            write.3
        );
    }
}

#[test]
fn an_import_whose_check_skipped_a_declaration_gets_no_interface() {
    // `Lib` asks for `--without-K` and then uses K, which `agda` rejects, so
    // `agda` rejects `Use` too.  This build skips the failing declaration
    // while seeding the cone and rejects `Use` with `Lib`'s error (exit 42):
    // `Lib` is *incomplete*.  The front end has nothing against `Lib`, so the reader
    // cannot tell; the only thing standing between `Lib`'s remaining
    // definitions and an importable image is the writer's test that the
    // module's own check skipped nothing.  Must-fail: without
    // `seed.first_failure` in `check_cone_writing`'s test, `Use` is exit 0 --
    // a wrong accept against `agda`, not merely against the cold run.
    let s = Scratch::new("imp-skipped");
    s.write(
        "Lib.agda",
        "{-# OPTIONS --without-K #-}\nmodule Lib where\n\
         open import Agda.Builtin.Nat public\nopen import Agda.Builtin.Equality public\n\n\
         K : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\nK refl = refl\n\n\
         good : Nat\ngood = 1\n",
    );
    let usem = "module Use where\nopen import Lib\n\nz : Nat\nz = good\n";
    s.write("Use.agda", usem);
    // `Lib`'s skipped declaration is a type error and the cone's first hole,
    // so the run's verdict is that error (42), as `agda`'s is.
    let cold = cached(&s, &["--ignore-interfaces", "Use.agda"]);
    assert_eq!(cold.0, 42, "the fixture must be rejected cold: {cold:?}");
    assert_eq!(cached(&s, &["Use.agda"]).0, 42);
    touch_main(&s, "Use.agda", usem, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!(warm.0, 42, "accepted over an import with a hole in it: {warm:?}");
    assert!(!imported_from_iface(&warm.3, "Lib"), "{:?}", warm.3);
}

#[test]
fn an_import_checked_against_an_older_image_of_its_own_import_is_checked_again() {
    // `loadDecodedModule`'s per-import hash test, as this build has it: `Mid`
    // records the identity of the `Lib` image it was checked against.  After
    // `Lib` changes, `Mid`'s `lemma` is false (`double 2` is 6), so `Mid` must
    // be checked again and rejected, not answered out of its image -- where
    // `lemma` would still say `double 2 ≡ 4` and `Use` would accept it.
    // Must-fail: without the image-identity test on `deps` in
    // `FileImports::from_interface`, `Use` is exit 0.
    let s = Scratch::new("imp-chain");
    s.write("Lib.agda", LIB);
    let mid = "module Mid where\nopen import Lib public\n\n\
               lemma : double 2 ≡ 4\nlemma = refl\n";
    let usem = "module Use where\nopen import Mid\n\nbad : double 2 ≡ 4\nbad = lemma\n";
    s.write("Mid.agda", mid);
    s.write("Use.agda", usem);
    assert_eq!(cached(&s, &["Use.agda"]).0, 0);
    s.write(
        "Lib.agda",
        &LIB.replace(
            "double (suc n) = suc (suc (double n))",
            "double (suc n) = suc (suc (suc (double n)))",
        ),
    );
    touch_main(&s, "Use.agda", usem, 1);
    let warm = cached(&s, &["Use.agda"]);
    assert_ne!(warm.0, 0, "a lemma checked against an older import was believed: {warm:?}");
    assert!(!imported_from_iface(&warm.3, "Mid"), "{:?}", warm.3);
    touch_main(&s, "Use.agda", usem, 2);
    let cold = cached(&s, &["--ignore-interfaces", "Use.agda"]);
    let warm = cached(&s, &["Use.agda"]);
    assert_eq!((warm.0, &warm.1, &warm.2), (cold.0, &cold.1, &cold.2));
}

#[test]
fn changing_the_options_an_import_was_checked_under_rebuilds_it() {
    // `recheckBecausePragmaOptionsChanged`.  `K` needs K; under `--without-K`
    // it does not check, and `Use` cannot be accepted.  An importer answering
    // `Lib` out of the image written without the flag would accept it.
    // Must-fail: without the option-fingerprint test in
    // `FileImports::from_interface` the second run is exit 0.
    let s = Scratch::new("imp-options");
    s.write(
        "Lib.agda",
        "module Lib where\nopen import Agda.Builtin.Equality public\n\n\
         K : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\nK refl = refl\n",
    );
    let usem = "module Use where\nopen import Lib\n\n\
                k : {A : Set} {x : A} (p : x ≡ x) → p ≡ refl\nk = K\n";
    s.write("Use.agda", usem);
    assert_eq!(cached(&s, &["Use.agda"]).0, 0);
    touch_main(&s, "Use.agda", usem, 1);
    let warm = cached(&s, &["--without-K", "Use.agda"]);
    assert_ne!(warm.0, 0, "K was used over an import checked with K: {warm:?}");
    assert!(!imported_from_iface(&warm.3, "Lib"), "{:?}", warm.3);
    touch_main(&s, "Use.agda", usem, 2);
    let cold = cached(&s, &["--ignore-interfaces", "--without-K", "Use.agda"]);
    let warm = cached(&s, &["--without-K", "Use.agda"]);
    assert_eq!((warm.0, &warm.1, &warm.2), (cold.0, &cold.1, &cold.2));
}

/* -------------------------------------------------------------------------- */
/* Warm and cold agree on levels                                              */
/* -------------------------------------------------------------------------- */

// The 2026-10-29 cubical census: `Cubical.Foundations.Equiv.Base` was accepted
// cold and rejected warm (`[UnequalTypes]`), because a level's summands were
// ordered by `TermId` — allocation order, which differs between a session that
// checks an import and one that loads it from an image — while `equalLevel`
// pairs summands positionally.  `ℓ i1` written by the user and `ℓ i1` reduced
// out of `ℓ (φ ∨ i1)` differ only in their `ConInfo`, so they were two handles
// that sorted on opposite sides of `ℓ φ` in one of the two runs.  The fix
// orders and merges summands by upstream's `Ord Term`
// (`agda_tc::syntax_internal::ord`), which ignores the `ConInfo`.

const LV_DEF: &str = "\
{-# OPTIONS --cubical #-}
module LvDef where
open import Agda.Primitive

postulate F : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
";

/// `scripts/cubical-census/repro/iwc/IwcMain2.agda`: agda accepts it.
const LV_ACC: &str = "\
{-# OPTIONS --cubical #-}
module LvAcc where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
open import LvDef using (F)

refl : ∀ {a} {A : Set a} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ {ℓ : I → Level} (A : (i : I) → Set (ℓ i)) (φ : I) where
  _ : F (A φ) (A (φ ∨ i1)) ≡ F (A φ) (A i1)
  _ = refl
";

/// The same with `φ ∨ i0`, which is `φ`, not `i1`: agda rejects it.
const LV_REJ: &str = "\
{-# OPTIONS --cubical #-}
module LvRej where
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
open import LvDef using (F)

refl : ∀ {a} {A : Set a} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ {ℓ : I → Level} (A : (i : I) → Set (ℓ i)) (φ : I) where
  _ : F (A φ) (A (φ ∨ i0)) ≡ F (A φ) (A i1)
  _ = refl
";

/// Writes `LvDef`'s image from a session that imports it *before* the cubical
/// modules, the reverse of `LvAcc`/`LvRej`, so the two sessions intern the
/// names and atoms involved in different orders.
const LV_WRITER: &str = "\
{-# OPTIONS --cubical #-}
module LvWriter where
open import LvDef using (F)
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primIMax to _∨_)
open import Agda.Builtin.Cubical.Path

G : ∀ {a b} (A : Set a) (B : Set b) → Set (b ⊔ a)
G A B = F B A
";

/// Cold, then warm over images written by `writer` (or by a plain write run
/// of `main` itself): the verdict, the output and the error text must not
/// change, and the warm run must really have answered `LvDef` from its image.
fn lv_cold_and_warm(tag: &str, main: &str, body: &str, writer: Option<&str>) -> (i32, i32) {
    let s = Scratch::new(tag);
    s.write("LvDef.agda", LV_DEF);
    s.write("LvWriter.agda", LV_WRITER);
    let file = format!("{main}.agda");
    s.write(&file, body);
    let cold = cached(&s, &["--ignore-interfaces", &file]);
    match writer {
        Some(w) => {
            let wr = cached(&s, &[w]);
            assert_eq!(wr.0, 0, "the image writer must be accepted: {wr:?}");
        }
        None => {
            let wr = cached(&s, &[&file]);
            assert_eq!((wr.0, &wr.1, &wr.2), (cold.0, &cold.1, &cold.2), "write run");
        }
    }
    touch_main(&s, &file, body, 1);
    let warm = cached(&s, &[&file]);
    assert!(imported_from_iface(&warm.3, "LvDef"), "LvDef was not loaded: {:?}", warm.3);
    assert_eq!(
        (warm.0, &warm.1, &warm.2),
        (cold.0, &cold.1, &cold.2),
        "warm and cold disagree"
    );
    (cold.0, warm.0)
}

#[test]
fn a_level_compared_over_an_imported_image_gets_the_cold_verdict() {
    // Must-fail: sorting summands by `TermId` again (in
    // `syntax_internal::arena::canonical_summands` and
    // `conversion::levels::level_max_view`) makes the warm run exit 42.
    assert_eq!(lv_cold_and_warm("lv-acc", "LvAcc", LV_ACC, None), (0, 0));
    let (cold, warm) = lv_cold_and_warm("lv-rej", "LvRej", LV_REJ, None);
    assert_ne!(cold, 0, "φ ∨ i0 is not i1");
    assert_eq!(cold, warm);
}

#[test]
fn a_level_image_written_in_another_import_order_gets_the_cold_verdict() {
    assert_eq!(
        lv_cold_and_warm("lv-acc-order", "LvAcc", LV_ACC, Some("LvWriter.agda")),
        (0, 0)
    );
    let (cold, warm) = lv_cold_and_warm("lv-rej-order", "LvRej", LV_REJ, Some("LvWriter.agda"));
    assert_ne!(cold, 0, "φ ∨ i0 is not i1");
    assert_eq!(cold, warm);
}
