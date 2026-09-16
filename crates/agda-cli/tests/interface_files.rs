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
        let dir = std::env::temp_dir().join(format!(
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
        let out = Command::new(RAGDA)
            .arg("-v1")
            .args(args)
            .current_dir(&self.dir)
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
                    } else if p.extension().is_some_and(|x| x == "agdai") {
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

fn wrote(lines: &[String]) -> bool {
    lines.iter().any(|l| l.starts_with("wrote "))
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
    // read an `.agdai`, so §6.2's benchmark 4 could not be run at all.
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

#[test]
fn a_module_with_warnings_says_the_same_thing_warm_as_cold() {
    // The interface records no `iWarnings`.  That is harmless exactly as long
    // as this build renders no warning: both the cold and the warm path end in
    // `Outcome::Ok { stdout: String::new() }`, so the two runs are byte-
    // identical and the cache is faithful.
    //
    // **When this test fails, the fix is not to change this test.** It is to
    // add a `WARNINGS` section to the format, or — if that is too much for the
    // session in hand — to refuse to write an interface for a module with
    // warnings, which is the conservative direction and costs only cache
    // coverage.  Either way the failure is the signal, and it arrives before
    // the divergence ships rather than after.
    //
    // `_&&_` with no fixity declaration is `UnknownFixityInMixfixDecl`.
    let s = Scratch::new("warnings");
    s.write(
        "Iface.agda",
        "module Iface where\n\
         \n\
         data Bool : Set where\n\
         \x20 true  : Bool\n\
         \x20 false : Bool\n\
         \n\
         _&&_ : Bool -> Bool -> Bool\n\
         true  && b = b\n\
         false && b = false\n",
    );

    let plain = |s: &Scratch| {
        let out = Command::new(RAGDA)
            .arg("Iface.agda")
            .current_dir(&s.dir)
            .output()
            .unwrap();
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    // The fixture has to actually warn, or this test proves nothing.
    let dump = Command::new(RAGDA)
        .args(["--dump-ast", "Iface.agda"])
        .current_dir(&s.dir)
        .output()
        .unwrap();
    let dump = String::from_utf8_lossy(&dump.stdout).into_owned();
    assert!(
        dump.contains("scope warning"),
        "the fixture produces no warning, so this test is vacuous:\n{dump}"
    );

    let cold = plain(&s);
    assert!(wrote(&s.run(&["Iface.agda"]).1) || loaded(&s.run(&["Iface.agda"]).1));
    let warm = plain(&s);
    assert!(loaded(&s.run(&["Iface.agda"]).1), "the warm path was not taken");
    assert_eq!(cold, warm, "a warm run said something different from a cold one");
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
    let s = Scratch::new("primitive");
    s.write("Iface.agda", DATA_ONLY);
    let (_, lines) = s.run(&["Iface.agda"]);
    assert!(wrote(&lines), "{lines:?}");
    let (_, lines) = s.run(&["Iface.agda"]);
    assert!(loaded(&lines), "{lines:?}");

    // Now put an `Agda/Primitive.agda` where the resolver will find it. The
    // source has not changed and neither have the options, so *only* the
    // unresolved-name check can catch this.
    std::fs::create_dir_all(s.dir.join("Agda")).unwrap();
    s.write("Agda/Primitive.agda", "module Agda.Primitive where\n");
    let (_, lines) = s.run(&["Iface.agda"]);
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
