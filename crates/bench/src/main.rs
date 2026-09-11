#![forbid(unsafe_code)]
//! `ragda-bench`: the three-way memory-and-time scoreboard.
//!
//! Implements the measurement methodology of `docs/TYPECHECKER-DESIGN.md`
//! §6.2 for three subjects — reference `agda`, `mikan`, and `ragda` — over the
//! five real-world workloads on this machine. Output is JSON (a baseline file
//! lives in `crates/bench/baseline/`) plus a Markdown scoreboard with explicit
//! *smallest peak RSS* and *fastest* winners per workload.
//!
//! # Safety: the cap is not optional
//!
//! Cubical's own build declares `+RTS -M32G` on a 32 GB machine. Every
//! reference-Agda run therefore executes inside a hard cgroup cap:
//!
//! ```text
//! systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- agda …
//! ```
//!
//! The cap is applied by [`measure`], defaults to 10 GiB, and this binary
//! **refuses** a `--cap` above 12 GiB. A run that exceeds it is killed inside
//! its own cgroup, the machine survives, and "killed at 10 GiB" is recorded as
//! a result (`status: oom-killed`) rather than as an error — it is exactly the
//! kind of fact this project exists to publish.
//!
//! # Usage
//!
//! ```text
//! ragda-bench list
//! ragda-bench run --workload gsa --subject agda --subject ragda --out out.json
//! ragda-bench run --workload cubical --cap 10G --timeout 5400 --out out.json
//! ragda-bench report --json out.json
//! ragda-bench compare --baseline baseline/scoreboard.json --current out.json
//! ragda-bench gen-everything --root ~/cubical --prefix Cubical/Foundations --out /tmp/E.agda
//! ragda-bench selftest
//! ```

mod measure;
mod report;
mod workload;

use measure::{Cap, Harness, RunSpec};
use report::{Counters, Host, Outcome, Scoreboard, Status, Sweep, Tolerances, SCHEMA, SUBJECTS};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use workload::{census, haskell_argv, source_files, workload, Depth, Entry, Mode, WORKLOADS};

/// The hard ceiling on `--cap`. Above this the machine, not the cgroup, starts
/// paying. Not a configuration knob.
const MAX_CAP_BYTES: u64 = 12 * (1 << 30);
const DEFAULT_CAP: &str = "10G";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.first().map(String::as_str) {
        Some("list") => cmd_list(),
        Some("run") => cmd_run(&args[1..]),
        Some("report") => cmd_report(&args[1..]),
        Some("merge") => cmd_merge(&args[1..]),
        Some("compare") => cmd_compare(&args[1..]),
        Some("gen-everything") => cmd_gen_everything(&args[1..]),
        Some("selftest") => cmd_selftest(),
        // Test fixtures for `selftest`; not part of the user interface.
        Some("__nop") => 0,
        Some("__balloon") => cmd_balloon(&args[1..]),
        Some("--help") | Some("-h") | None => {
            print!("{}", usage());
            0
        }
        Some(other) => {
            eprintln!("ragda-bench: unknown command `{other}`\n\n{}", usage());
            2
        }
    };
    std::process::exit(code);
}

fn usage() -> String {
    "ragda-bench — three-way (agda / ragda / mikan) memory and time scoreboard\n\
     \n\
     COMMANDS\n\
     \x20 list                       workloads, with file and line counts\n\
     \x20 run [OPTS]                 measure subjects on workloads, emit JSON\n\
     \x20 report --json F [--details]  render a scoreboard as Markdown\n\
     \x20 merge --out F IN...        combine per-run JSON into one scoreboard\n\
     \x20 compare --baseline A --current B   regression gate (5% RSS, 15% wall)\n\
     \x20 gen-everything ...         build a subset entry module for calibration\n\
     \x20 selftest                   check GNU time, the cgroup cap and the parsers\n\
     \n\
     run OPTIONS\n\
     \x20 --workload ID    repeatable; default: every workload\n\
     \x20 --subject S      repeatable; agda|ragda|mikan; default: all three\n\
     \x20 --mode cold|warm cold = --ignore-interfaces --no-write-interfaces\n\
     \x20 --cap SIZE       cgroup MemoryMax (default 10G, hard maximum 12G)\n\
     \x20 --timeout SECS   kill the run after this long\n\
     \x20 --agda PATH --mikan PATH --ragda PATH\n\
     \x20 --rts-max ARG    +RTS -M value; default: the workload's declared\n\
     \x20                  ceiling, clamped to fit under the cap\n\
     \x20 --sweep-limit N  measure only the first N files in a front-end sweep\n\
     \x20 --stop-at scope  in a per-file sweep, stop agda/mikan after scope\n\
     \x20                  checking (--only-scope-checking), the one setting that\n\
     \x20                  puts all three subjects at the same depth\n\
     \x20 --ragda-dump D   tokens|cst|ast|literate: measure one stage and count\n\
     \x20                  its output; pins the reported depth at that stage\n\
     \x20 --out FILE       JSON scoreboard (default: stdout)\n\
     \x20 --log-dir DIR    where subject stdout/stderr is kept\n\
     \x20 --no-curves      omit the 10 Hz RSS curves from the JSON\n\
     \x20 --dry-run        print the exact commands and exit\n"
        .to_owned()
}

/* -------------------------------------------------------------------------- */
/* list                                                                       */
/* -------------------------------------------------------------------------- */

fn cmd_list() -> i32 {
    for w in WORKLOADS {
        let c = census(Path::new(w.dir));
        let ext: Vec<String> = c
            .by_extension
            .iter()
            .map(|(e, n)| format!("{n}x {e}"))
            .collect();
        println!(
            "{:<20} {:<50} {:>5} files  {:>7} lines  [{}]\n{:22}{} declared -M{}\n",
            w.id,
            w.dir,
            c.files,
            c.lines,
            ext.join(", "),
            "",
            w.note,
            w.declared_rts_max.unwrap_or("(none)")
        );
    }
    0
}

/* -------------------------------------------------------------------------- */
/* run                                                                        */
/* -------------------------------------------------------------------------- */

struct RunOpts {
    workloads: Vec<String>,
    subjects: Vec<String>,
    mode: Mode,
    cap: String,
    timeout: Option<Duration>,
    agda: String,
    mikan: Option<String>,
    ragda: Option<String>,
    rts_max: Option<String>,
    sweep_limit: Option<usize>,
    /// `--ragda-dump tokens|cst|ast|literate`: measure one stage in isolation
    /// and count its output. Absent by default; see `Depth::ceiling_for_dump`.
    ragda_dump: Option<String>,
    /// `--stop-at scope`: in a per-file sweep, tell the *Haskell* subjects to
    /// stop after scope checking (`--only-scope-checking`). This is the single
    /// flag that makes a three-way comparison possible at all today, because
    /// it puts `agda` and `mikan` at exactly the depth `ragda` already
    /// reaches. Without it the Haskell columns are `full-check` and the
    /// reporter — correctly — refuses to compare them with anything of
    /// ragda's.
    stop_at_scope: bool,
    out: Option<PathBuf>,
    log_dir: PathBuf,
    keep_curves: bool,
    dry_run: bool,
}

fn cmd_run(args: &[String]) -> i32 {
    let mut o = RunOpts {
        workloads: Vec::new(),
        subjects: Vec::new(),
        mode: Mode::Cold,
        cap: DEFAULT_CAP.to_owned(),
        timeout: None,
        agda: "agda".to_owned(),
        mikan: None,
        ragda: default_ragda(),
        rts_max: None,
        sweep_limit: None,
        ragda_dump: None,
        stop_at_scope: false,
        out: None,
        log_dir: std::env::temp_dir().join("ragda-bench-logs"),
        keep_curves: true,
        dry_run: false,
    };
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let next = |i: &mut usize| -> String {
            *i += 1;
            args.get(*i).cloned().unwrap_or_default()
        };
        match a {
            "--workload" => o.workloads.push(next(&mut i)),
            "--subject" => o.subjects.push(next(&mut i)),
            "--mode" => {
                o.mode = match next(&mut i).as_str() {
                    "warm" => Mode::Warm,
                    "build" => Mode::Build,
                    _ => Mode::Cold,
                }
            }
            "--cap" => o.cap = next(&mut i),
            "--timeout" => o.timeout = next(&mut i).parse().ok().map(Duration::from_secs),
            "--agda" => o.agda = next(&mut i),
            "--mikan" => o.mikan = Some(next(&mut i)),
            "--ragda" => o.ragda = Some(next(&mut i)),
            "--rts-max" => o.rts_max = Some(next(&mut i)),
            "--sweep-limit" => o.sweep_limit = next(&mut i).parse().ok(),
            "--ragda-dump" => o.ragda_dump = Some(next(&mut i)),
            "--stop-at" => o.stop_at_scope = next(&mut i) == "scope",
            "--out" => o.out = Some(PathBuf::from(next(&mut i))),
            "--log-dir" => o.log_dir = PathBuf::from(next(&mut i)),
            "--no-curves" => o.keep_curves = false,
            "--dry-run" => o.dry_run = true,
            other => {
                eprintln!("ragda-bench run: unknown option `{other}`");
                return 2;
            }
        }
        i += 1;
    }
    if o.workloads.is_empty() {
        o.workloads = WORKLOADS.iter().map(|w| w.id.to_owned()).collect();
    }
    if o.subjects.is_empty() {
        o.subjects = SUBJECTS.iter().map(|s| (*s).to_owned()).collect();
    }
    match parse_size(&o.cap) {
        Some(b) if b <= MAX_CAP_BYTES => {}
        Some(b) => {
            eprintln!(
                "ragda-bench: refusing --cap {} ({:.1} GiB): the hard maximum is 12 GiB on a 32 GiB machine",
                o.cap,
                b as f64 / (1 << 30) as f64
            );
            return 2;
        }
        None => {
            eprintln!("ragda-bench: cannot parse --cap {}", o.cap);
            return 2;
        }
    }
    let _ = std::fs::create_dir_all(&o.log_dir);
    // Subjects run with the *workload* as their working directory, so a
    // relative `--log-dir` would put the logs — and, for a per-file sweep, the
    // rusage files the measurement is read back out of — somewhere inside the
    // user's library checkout, or nowhere at all. Resolve it once, here.
    if let Ok(p) = o.log_dir.canonicalize() {
        o.log_dir = p;
    }

    // Subject binaries are launched with the *workload* as the working
    // directory, so a relative path like `target/release/ragda` would be
    // resolved against `~/cubical` and fail with exit 127 — which, before this
    // was fixed, produced a sweep of 30 "successful" 1 MiB runs of nothing.
    // Anything path-like is canonicalised now; bare names stay on `$PATH`.
    o.agda = absolutise(&o.agda);
    o.mikan = o.mikan.as_deref().map(absolutise);
    o.ragda = o.ragda.as_deref().map(absolutise);

    let harness = Harness {
        keep_curves: o.keep_curves,
        ..Harness::default()
    };
    if harness.time_bin.is_none() {
        eprintln!(
            "ragda-bench: warning: no GNU time found; peak RSS falls back to /proc VmHWM sampling"
        );
    }

    let mut outcomes = Vec::new();
    for wid in &o.workloads {
        let Some(w) = workload(wid) else {
            eprintln!("ragda-bench: unknown workload `{wid}`");
            return 2;
        };
        let c = census(Path::new(w.dir));
        for subject in &o.subjects {
            let outcome = match subject.as_str() {
                "agda" => haskell_outcome(&harness, &o, w, &c, "agda", Some(o.agda.clone())),
                "mikan" => haskell_outcome(&harness, &o, w, &c, "mikan", o.mikan.clone()),
                "ragda" => ragda_outcome(&harness, &o, w, &c),
                other => {
                    eprintln!("ragda-bench: unknown subject `{other}`");
                    return 2;
                }
            };
            if let Some(out) = outcome {
                eprintln!(
                    "  {:<10} {:<22} {:<12} peak {:>10}  wall {:>8}  [{}]",
                    out.subject,
                    out.workload,
                    out.status.as_str(),
                    out.peak_rss().map(report::mib).unwrap_or_else(|| "-".into()),
                    out.wall_ms().map(report::secs).unwrap_or_else(|| "-".into()),
                    out.depth_class,
                );
                outcomes.push(out);
            }
        }
    }

    let board = Scoreboard {
        schema: SCHEMA,
        generated_unix: now_unix(),
        host: host_info(&o),
        outcomes,
    };
    let json = serde_json::to_string_pretty(&board).unwrap_or_default();
    match &o.out {
        Some(p) => {
            if let Err(e) = std::fs::write(p, json + "\n") {
                eprintln!("ragda-bench: cannot write {}: {e}", p.display());
                return 1;
            }
            eprintln!("\n{}", report::markdown(&board));
            eprintln!("wrote {}", p.display());
        }
        None => println!("{json}"),
    }
    0
}

/// Where a locally built `ragda` would be. Probed, not assumed: the binary is
/// absent whenever `agda-syntax` does not compile.
fn default_ragda() -> Option<String> {
    for p in [
        "target/release/ragda",
        "../../target/release/ragda",
        "target/debug/ragda",
    ] {
        if Path::new(p).exists() {
            return Some(p.to_owned());
        }
    }
    None
}

fn haskell_outcome(
    harness: &Harness,
    o: &RunOpts,
    w: &workload::Workload,
    c: &workload::FileCensus,
    subject: &str,
    bin: Option<String>,
) -> Option<Outcome> {
    let mut out = Outcome {
        workload: w.id.to_owned(),
        subject: subject.to_owned(),
        subject_version: String::new(),
        mode: o.mode.as_str().to_owned(),
        entry: match w.entry {
            Entry::BuildLibrary => "build-library".to_owned(),
            Entry::Module(rel) => format!("module:{rel}"),
            Entry::EverySourceFile => "per-file sweep of every source file".to_owned(),
        },
        depth: Depth::FullCheck,
        depth_class: Depth::FullCheck.class(),
        status: Status::Skipped,
        skip_reason: None,
        census: c.clone(),
        interfaces_present: 0,
        run: None,
        sweep: None,
        counters: Counters::unavailable(&format!(
            "{subject} is a Haskell program; §6.2's self-reported counters (intern hit rate, arena high-water) exist only in the Rust port"
        )),
    };
    let Some(bin) = bin else {
        out.skip_reason = Some(format!(
            "no {subject} binary given (--{subject} PATH) and none on PATH"
        ));
        return Some(out);
    };
    let version = version_of(&bin);
    if version.is_none() {
        out.skip_reason = Some(format!("`{bin} --version` did not run: not built"));
        return Some(out);
    }
    out.subject_version = version.unwrap();
    if let Some(v) = version_number(&out.subject_version) {
        out.interfaces_present = workload::interfaces_present(Path::new(w.dir), &v);
    }

    if w.entry == Entry::EverySourceFile {
        haskell_sweep(harness, o, w, subject, &bin, &mut out);
        return Some(out);
    }

    // The entry module must exist, or the measurement is of an error message.
    if let Entry::Module(rel) = w.entry {
        if !Path::new(w.dir).join(rel).exists() {
            out.skip_reason = Some(format!(
                "entry module {rel} is absent; generate it with `ragda-bench gen-everything`"
            ));
            return Some(out);
        }
    }

    let rts_stats = o.log_dir.join(format!("{}-{subject}-{}.rts", w.id, o.mode.as_str()));
    let rts_max = o.rts_max.clone().or_else(|| clamp_rts_max(w.declared_rts_max, &o.cap));
    let argv = haskell_argv(&bin, w, o.mode, &rts_stats, rts_max.as_deref());
    let spec = RunSpec {
        argv,
        cwd: PathBuf::from(w.dir),
        cap: Some(Cap::of(&o.cap)),
        timeout: o.timeout,
        rts_stats_file: Some(rts_stats),
        stdout_file: None,
        log_file: Some(o.log_dir.join(format!("{}-{subject}-{}.log", w.id, o.mode.as_str()))),
    };
    if o.dry_run {
        println!("cd {} && {}", spec.cwd.display(), shell_join(&spec.argv));
        out.skip_reason = Some("dry run".to_owned());
        return Some(out);
    }
    let run = match harness.run(&spec) {
        Ok(r) => r,
        Err(e) => {
            out.skip_reason = Some(format!("could not spawn: {e}"));
            return Some(out);
        }
    };
    out.status = classify(&run);
    out.run = Some(run);
    Some(out)
}

/// Per-file sweep of a Haskell subject over a corpus of independent test
/// modules (`Entry::EverySourceFile`).
///
/// # Why one scope rather than one scope per file
///
/// The safety rule is that *every* reference-Agda or Mikan process runs inside
/// a 10 GiB cgroup cap. One `systemd-run --scope` per file would honour that
/// literally and cost ~50 ms of scope setup against files that take 20 ms to
/// check — the measurement would mostly be systemd. So the whole loop is put
/// inside **one** scope instead: a cgroup bounds every process in it, not just
/// the first, so the cap is exactly as binding, and the per-file wall clocks
/// stop being dominated by the harness.
///
/// # Why the aggregation is the same shape as ragda's
///
/// The outer GNU `time` reports `ru_maxrss` for the whole tree, which for a
/// *sequential* loop of one-shot children is the maximum of the per-file
/// peaks — the same aggregation `ragda_outcome` uses, and recorded under the
/// same field name. Per-file wall clock and peak RSS come from an inner GNU
/// `time` per file, so the median is measured rather than modelled.
fn haskell_sweep(
    harness: &Harness,
    o: &RunOpts,
    w: &workload::Workload,
    subject: &str,
    bin: &str,
    out: &mut Outcome,
) {
    let Some(time_bin) = harness.time_bin.clone() else {
        out.skip_reason = Some(
            "a per-file Haskell sweep needs GNU time for the inner per-file rusage, and none \
             was found (on NixOS it is /run/current-system/sw/bin/time, not /usr/bin/time)"
                .to_owned(),
        );
        return;
    };
    // `--only-scope-checking` is what makes a same-depth comparison possible:
    // it stops `agda`/`mikan` exactly where `ragda` stops. Without it the
    // Haskell subjects are at `full-check` and the reporter refuses — rightly
    // — to put them in a table with a front end.
    out.depth = if o.stop_at_scope {
        Depth::ScopeCheck
    } else {
        Depth::FullCheck
    };
    out.depth_class = out.depth.class();
    out.mode = "per-file".to_owned();
    // A scope-check pass is a *different measurement of the same subject*, so
    // it gets its own name — exactly as `ragda[tokens]` does. Without this the
    // scope and full-check sweeps of one workload collide on
    // `(workload, subject)` and a merge silently keeps whichever ran last,
    // which is the shallower one.
    if o.stop_at_scope {
        out.subject = format!("{subject}[scope]");
    }

    let files = source_files(Path::new(w.dir));
    let files: Vec<PathBuf> = match o.sweep_limit {
        Some(n) => files.into_iter().take(n).collect(),
        None => files,
    };
    if files.is_empty() {
        out.skip_reason = Some(format!("no source files under {}", w.dir));
        return;
    }

    let mut flags: Vec<String> = vec![
        "-v0".to_owned(),
        "--ignore-interfaces".to_owned(),
        "--no-libraries".to_owned(),
    ];
    if o.stop_at_scope {
        flags.push("--only-scope-checking".to_owned());
    }
    // Everything the workload declares *except* the path to `lib/prim`. That
    // one exists for `ragda`, which has no data directory; handing it to
    // `agda` or `mikan` gives them two copies of `Agda.Primitive` on the
    // include path and every single file dies with
    // `[AmbiguousTopLevelModuleName]` in 30 ms. A 2069-file sweep of that
    // looks exactly like a very fast type checker.
    flags.extend(
        w.extra_flags
            .iter()
            .filter(|f| **f != workload::PRIM)
            .map(|s| s.to_string()),
    );

    let dir = o.log_dir.join(format!("{}-{subject}-sweep", w.id));
    let _ = std::fs::remove_dir_all(&dir);
    if std::fs::create_dir_all(&dir).is_err() {
        out.skip_reason = Some(format!("cannot create {}", dir.display()));
        return;
    }
    let list = dir.join("files.txt");
    let rusage = dir.join("rusage");
    let _ = std::fs::create_dir_all(&rusage);
    let body: String = files
        .iter()
        .map(|f| format!("{}\n", f.display()))
        .collect::<String>();
    if std::fs::write(&list, body).is_err() {
        out.skip_reason = Some(format!("cannot write {}", list.display()));
        return;
    }

    // A per-file timeout inside the loop, so one pathological module cannot
    // consume the whole sweep's budget. `timeout` is inside `time`, so `%x` is
    // 124 for a killed file and the row is still recorded.
    let script = dir.join("sweep.sh");
    let text = format!(
        // Both streams into one per-sweep log, with the file name first: Agda
        // puts its diagnostics on *stdout*, so discarding stdout would leave a
        // sweep in which 2069 files failed and nothing said why.
        "set -u\n\
         n=0\n\
         while IFS= read -r f; do\n\
         \x20 n=$((n+1))\n\
         \x20 echo \"### $f\" >>'{errs}'\n\
         \x20 '{time}' -f '%e %M %x' -o '{rus}'/$n.r timeout {per_file} '{bin}' {flags} \"$f\" \
             >>'{errs}' 2>&1 || true\n\
         done < '{list}'\n",
        time = time_bin.display(),
        rus = rusage.display(),
        per_file = PER_FILE_TIMEOUT_S,
        bin = bin,
        flags = flags
            .iter()
            .map(|f| format!("'{f}'"))
            .collect::<Vec<_>>()
            .join(" "),
        errs = dir.join("stderr.log").display(),
        list = list.display(),
    );
    if std::fs::write(&script, text).is_err() {
        out.skip_reason = Some(format!("cannot write {}", script.display()));
        return;
    }

    let spec = RunSpec {
        argv: vec!["bash".to_owned(), script.display().to_string()],
        cwd: PathBuf::from(w.dir),
        cap: Some(Cap::of(&o.cap)),
        timeout: o.timeout,
        rts_stats_file: None,
        stdout_file: None,
        log_file: Some(dir.join("harness.log")),
    };
    if o.dry_run {
        println!(
            "cd {} && bash {}   # {} files, one '{}' per file",
            spec.cwd.display(),
            script.display(),
            files.len(),
            bin
        );
        out.skip_reason = Some("dry run".to_owned());
        return;
    }
    let run = match harness.run(&spec) {
        Ok(r) => r,
        Err(e) => {
            out.skip_reason = Some(format!("could not spawn the sweep: {e}"));
            return;
        }
    };

    let mut sweep = Sweep {
        aggregation: format!(
            "per-file: one `{subject}` process per file inside ONE {} cgroup scope; wall summed \
             from the inner GNU time, peak RSS maximised. Stopping point: {}",
            o.cap,
            if o.stop_at_scope {
                "--only-scope-checking (same depth as ragda today)"
            } else {
                "full type check"
            },
        ),
        ..Sweep::default()
    };
    let mut peaks: Vec<u64> = Vec::new();
    let mut walls: Vec<u64> = Vec::new();
    for i in 1..=files.len() {
        let Ok(t) = std::fs::read_to_string(rusage.join(format!("{i}.r"))) else {
            // No rusage file: the loop never reached this file, because the
            // whole sweep was killed or timed out. Not counted as attempted.
            continue;
        };
        // GNU time prepends `Command exited with non-zero status N` *before*
        // the `-f` line whenever the child fails, and a test corpus is mostly
        // children that fail. Reading the first token therefore parsed
        // "Command" and dropped every unsuccessful file — which on a Fail
        // suite is nearly all of them, leaving a sweep of one row.
        let mut it = t.lines().rev().find(|l| !l.trim().is_empty())
            .unwrap_or_default()
            .split_whitespace();
        let (Some(e), Some(m), Some(x)) = (it.next(), it.next(), it.next()) else {
            continue;
        };
        let (Ok(secs), Ok(kb), Ok(code)) = (e.parse::<f64>(), m.parse::<u64>(), x.parse::<i32>())
        else {
            continue;
        };
        sweep.files_attempted += 1;
        let ms = (secs * 1000.0) as u64;
        sweep.total_child_wall_ms += ms;
        sweep.total_wall_ms += ms;
        sweep.max_per_file_wall_ms = sweep.max_per_file_wall_ms.max(ms);
        peaks.push(kb * 1024);
        walls.push(ms);
        if code == 0 {
            sweep.files_exit_zero += 1;
        } else if code != 124 {
            // Any non-zero, non-timeout exit from a Haskell subject is a real
            // diagnostic: these binaries have a type checker, so they are
            // never `unimplemented`.
            sweep.files_with_diagnostics += 1;
        }
        match sweep.exit_codes.iter_mut().find(|(c, _)| *c == code) {
            Some((_, n)) => *n += 1,
            None => sweep.exit_codes.push((code, 1)),
        }
    }
    sweep.exit_codes.sort_by_key(|(c, _)| *c);
    summarise(&mut sweep, &mut peaks, &mut walls);

    out.status = if sweep.files_attempted == 0 {
        Status::Failed
    } else if run.timed_out || sweep.files_attempted < files.len() as u64 {
        // A partial sweep is a bounded result, never a completion.
        Status::TimedOut
    } else if run.oom_killed > 0 {
        Status::OomKilled
    } else {
        Status::Ok
    };
    out.sweep = Some(sweep);
    out.run = Some(run);
}

/// Fill a sweep's per-file distribution fields.
///
/// Median *and* p95 *and* max, because on this corpus they are three different
/// stories: `~/agda/test` has a per-file peak-RSS median of 8 MiB, a p95of
/// 14 MiB and a max of 1.7 GiB. A table with only the median describes a
/// program that never needs memory; one with only the max describes a program
/// that always does. Both would be true numbers and both would mislead.
fn summarise(sweep: &mut Sweep, peaks: &mut Vec<u64>, walls: &mut Vec<u64>) {
    peaks.sort_unstable();
    walls.sort_unstable();
    sweep.max_per_file_peak_rss_bytes = peaks.last().copied().unwrap_or(0);
    sweep.median_per_file_peak_rss_bytes = percentile(peaks, 0.50);
    sweep.p95_per_file_peak_rss_bytes = percentile(peaks, 0.95);
    sweep.median_per_file_wall_ms = percentile(walls, 0.50);
    sweep.p95_per_file_wall_ms = percentile(walls, 0.95);
}

/// Nearest-rank percentile of an already sorted slice.
fn percentile(sorted: &[u64], p: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let i = ((sorted.len() - 1) as f64 * p).round() as usize;
    sorted[i.min(sorted.len() - 1)]
}

/// Per-file wall-clock budget inside a sweep. Generous for a single-module
/// regression test, small enough that one pathological file cannot eat an
/// hour of a 2000-file sweep.
const PER_FILE_TIMEOUT_S: u64 = 120;

fn classify(run: &measure::Run) -> Status {
    if run.oom_killed > 0 {
        Status::OomKilled
    } else if run.timed_out {
        Status::TimedOut
    } else if run.succeeded() {
        Status::Ok
    } else {
        Status::Failed
    }
}

/// `ragda` is measured with one process per file, because it has no
/// whole-library driver. The aggregate is therefore a sum of wall clocks and a
/// **max** of per-file peaks, which [`Sweep::aggregation`] records so the
/// number is never read as a whole-library figure.
fn ragda_outcome(
    harness: &Harness,
    o: &RunOpts,
    w: &workload::Workload,
    c: &workload::FileCensus,
) -> Option<Outcome> {
    let mut out = Outcome {
        workload: w.id.to_owned(),
        // A dump pass is a *different measurement of the same subject*, so it
        // gets its own name: `ragda[tokens]` measures only the lexer. Without
        // this, the three passes collide on `(workload, subject)` and a merge
        // keeps whichever ran last. The plain `ragda` row — the deepest
        // verified pipeline — is the one that belongs in the three-column
        // scoreboard.
        subject: match &o.ragda_dump {
            Some(d) => format!("ragda[{d}]"),
            None => "ragda".to_owned(),
        },
        subject_version: String::new(),
        mode: "per-file".to_owned(),
        entry: "per-file sweep of every source file".to_owned(),
        depth: Depth::Unimplemented {
            stage: "unknown".to_owned(),
        },
        depth_class: String::new(),
        status: Status::Skipped,
        skip_reason: None,
        census: c.clone(),
        interfaces_present: 0,
        run: None,
        sweep: None,
        counters: Counters::unavailable(
            "ragda emits no §6.2 counters yet: no term arena, no intern table, so no intern hit rate. \
             The harness passes --stats-json and ingests them the moment the binary accepts the flag.",
        ),
    };
    let Some(bin) = o.ragda.clone() else {
        out.depth_class = out.depth.class();
        out.skip_reason = Some(
            "no ragda binary: `cargo build -p agda-cli` produces one only with --features lexer, \
             and agda-syntax does not compile while the parser is being reconciled"
                .to_owned(),
        );
        return Some(out);
    };
    out.subject_version = version_of(&bin).unwrap_or_else(|| "unknown".to_owned());

    let files = source_files(Path::new(w.dir));
    let files: Vec<PathBuf> = match o.sweep_limit {
        Some(n) => files.into_iter().take(n).collect(),
        None => files,
    };
    if o.dry_run {
        println!(
            "cd {} && {} {}   # x{} files",
            w.dir,
            bin,
            files
                .first()
                .map(|f| f.display().to_string())
                .unwrap_or_default(),
            files.len()
        );
        out.depth_class = out.depth.class();
        out.skip_reason = Some("dry run".to_owned());
        return Some(out);
    }

    // Does this ragda emit §6.2 counters? Probe rather than assume, so the
    // field fills itself in when the flag appears.
    let stats_json = o.log_dir.join(format!("{}-ragda.counters.json", w.id));
    let supports_stats = help_mentions(&bin, "--stats-json");

    // `--dump-tokens` makes the lexer's output countable (tokens/second is the
    // front end's own headline metric) at the cost of pinning the depth
    // ceiling at `Lex`. With no dump flag the run goes as deep as the port can
    // and the depth label upgrades itself, which is why that is the default.
    //
    // But the `unimplemented` marker cannot be taken entirely at face value.
    // With no dump flag today's `ragda` reports `unimplemented: typecheck`,
    // and the marker's contract implies every earlier stage ran — while in
    // fact `pipeline.rs` walks *past* the scope checker without scope checking
    // (it only reports `scope-check` when `--dump-ast` asks for abstract
    // syntax). Believing the marker would credit the port with a scope check
    // it did not perform. So the ceiling is *verified* first, by asking the
    // binary for the deepest dump it can actually produce.
    let verified = probe_ceiling(&bin, files.first());
    let ceiling = match o.ragda_dump.as_deref() {
        Some(d) => Depth::ceiling_for_dump(Some(d)),
        None => verified.clone(),
    };
    let mut sweep = Sweep {
        aggregation: format!(
            "per-file: one process per file, wall summed, peak RSS maximised{}. \
             Deepest stage verified by probing the binary's own dumps: {}",
            match &o.ragda_dump {
                Some(d) => format!("; --dump-{d}"),
                None => ", full pipeline as far as the port goes".to_owned(),
            },
            verified.class(),
        ),
        ..Sweep::default()
    };
    let mut peaks: Vec<u64> = Vec::new();
    let mut walls: Vec<u64> = Vec::new();
    let mut depth = ceiling.clone();
    let log = o.log_dir.join(format!("{}-ragda.log", w.id));
    let _ = std::fs::write(&log, "");
    let per_file_log = o.log_dir.join("ragda-current-file.err");
    let per_file_out = o.log_dir.join("ragda-current-file.out");
    for f in &files {
        let mut argv = vec![bin.clone(), "--max-heap-mb".to_owned(), "2048".to_owned()];
        if let Some(d) = &o.ragda_dump {
            argv.push(format!("--dump-{d}"));
        }
        if supports_stats {
            argv.push(format!("--stats-json={}", stats_json.display()));
        }
        // The workload's own include paths, and *only* those. Omitting them
        // used to be invisible: without `-i…/lib/prim` ragda cannot find
        // `Agda.Builtin.*`, so 1933 files of ~/agda/test stopped with
        // `unimplemented: scope-check: Not in scope: Bool`, and the sweep
        // reported a shallower depth for the port than it actually has — a
        // harness fault charged to the subject.
        //
        // The rest of `extra_flags` is deliberately *not* passed. Those are
        // dialect and warning options a library needs from a type checker
        // (`--prop`, `-WnoUnsupportedIndexedMatch`); handing them to a front
        // end that correctly answers `unimplemented: lex: -W…` would pin the
        // whole workload's depth to the flag rather than to the pipeline.
        // Include paths say *where the files are*; the others say *how to
        // check them*, and only the first question is one this sweep asks.
        argv.extend(
            w.extra_flags
                .iter()
                .filter(|f| f.starts_with("-i"))
                .map(|s| s.to_string()),
        );
        argv.push(f.display().to_string());
        let spec = RunSpec {
            argv,
            cwd: PathBuf::from(w.dir),
            // No cgroup scope: one `systemd-run` per file would cost more than
            // the measurement, and ragda's own --max-heap-mb watchdog bounds it.
            cap: None,
            timeout: Some(Duration::from_secs(120)),
            rts_stats_file: None,
            log_file: Some(per_file_log.clone()),
            stdout_file: Some(per_file_out.clone()),
        };
        let Ok(run) = harness.run(&spec) else { continue };
        sweep.files_attempted += 1;
        if run.exit_code == Some(0) {
            sweep.files_exit_zero += 1;
        }
        let code = run.exit_code.unwrap_or(-1);
        match sweep.exit_codes.iter_mut().find(|(c, _)| *c == code) {
            Some((_, n)) => *n += 1,
            None => sweep.exit_codes.push((code, 1)),
        }
        sweep.total_wall_ms += run.wall_ms;
        sweep.total_child_wall_ms += run.child_wall_ms.unwrap_or(run.wall_ms);
        sweep.max_per_file_wall_ms = sweep.max_per_file_wall_ms.max(run.wall_ms);
        // Harness-observed, not GNU time's `%e`: `%e` has 10 ms resolution and
        // a 5 ms lexer run underflows it to zero, which would put a median of
        // 0 ms in the table.
        walls.push(run.wall_ms);
        if let Some(p) = run.peak_for_report() {
            peaks.push(p);
        }
        if o.ragda_dump.as_deref() == Some("tokens") {
            // Data lines only: the dump format reserves `#` for comments.
            // Gated on the *tokens* dump specifically: a `--dump-cst` run also
            // emits one data line per node, and counting those as "tokens"
            // would put a made-up number in the throughput column.
            sweep.tokens += std::fs::read_to_string(&per_file_out)
                .map(|t| t.lines().filter(|l| !l.starts_with('#')).count() as u64)
                .unwrap_or(0);
        }
        let text = std::fs::read_to_string(&per_file_log).unwrap_or_default();
        if code == 126 || code == 127 {
            // The wrapper could not execute the subject. That is a harness
            // fault and says nothing about the port, so it is never allowed to
            // set a depth.
            sweep.files_harness_error += 1;
        } else if code == 42 {
            // A real Agda-shaped diagnostic: the stage ran and rejected the
            // file. It says nothing about how deep the port goes, so it is
            // counted and then kept out of the depth calculation.
            sweep.files_with_diagnostics += 1;
        } else {
            let this = Depth::from_ragda_output(&ceiling, run.exit_code, &text);
            if let Depth::Unimplemented { stage } = &this {
                if !sweep.stages_blocked.contains(stage) {
                    sweep.stages_blocked.push(stage.clone());
                }
            }
            // The workload's depth is the *shallowest* any file reached:
            // claiming the best case would overstate what the port can do.
            if rank(&this) < rank(&depth) {
                depth = this;
            }
        }
        let _ = std::fs::OpenOptions::new()
            .append(true)
            .open(&log)
            .map(|mut h| {
                use std::io::Write;
                let _ = writeln!(h, "{} -> exit {code}: {}", f.display(), text.trim());
            });
    }
    summarise(&mut sweep, &mut peaks, &mut walls);

    if supports_stats {
        if let Some(c) = std::fs::read_to_string(&stats_json)
            .ok()
            .and_then(|t| serde_json::from_str::<Counters>(&t).ok())
        {
            out.counters = c;
        }
    }
    out.status = if sweep.files_attempted == 0 || sweep.files_harness_error > 0 {
        if sweep.files_harness_error > 0 {
            out.skip_reason = Some(format!(
                "{} of {} files could not be executed (exit 126/127): the sweep is void",
                sweep.files_harness_error, sweep.files_attempted
            ));
        }
        Status::Skipped
    } else if sweep.files_exit_zero == sweep.files_attempted && matches!(depth, Depth::FullCheck) {
        Status::Ok
    } else if matches!(depth, Depth::FullCheck) {
        Status::Failed
    } else {
        // Every file honestly reported a missing stage. That is not a failure
        // of the run; it is the state of the port, and the depth label carries
        // it.
        Status::Ok
    };
    out.depth_class = depth.class();
    out.depth = depth;
    out.sweep = Some(sweep);
    out.run = None;
    Some(out)
}

/// The deepest stage `bin` can be *shown* to perform, by asking it for each
/// stage's dump in turn and seeing which ones exit 0.
///
/// `--dump-ast` -> scope check, `--dump-cst` -> parse, `--dump-tokens` -> lex.
/// This is the antidote to trusting the `unimplemented` marker's implication
/// that everything before the named stage ran: a stage that is silently
/// skipped cannot produce its dump, so it cannot pass this probe.
fn probe_ceiling(bin: &str, file: Option<&PathBuf>) -> Depth {
    let Some(file) = file else {
        return Depth::Unimplemented {
            stage: "unknown".to_owned(),
        };
    };
    for (flag, depth) in [
        ("--dump-ast", Depth::ScopeCheck),
        ("--dump-cst", Depth::Parse),
        ("--dump-tokens", Depth::Lex),
    ] {
        let ok = Command::new(bin)
            .arg(flag)
            .arg(file)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if ok {
            return depth;
        }
    }
    Depth::Unimplemented {
        stage: "lex".to_owned(),
    }
}

fn rank(d: &Depth) -> u32 {
    d.rank()
}

/* -------------------------------------------------------------------------- */
/* report / compare / gen-everything / selftest                               */
/* -------------------------------------------------------------------------- */

fn cmd_report(args: &[String]) -> i32 {
    let Some(path) = flag(args, "--json") else {
        eprintln!("ragda-bench report: --json FILE is required");
        return 2;
    };
    let Ok(text) = std::fs::read_to_string(&path) else {
        eprintln!("ragda-bench report: cannot read {path}");
        return 1;
    };
    match serde_json::from_str::<Scoreboard>(&text) {
        Ok(board) => {
            print!("{}", report::markdown(&board));
            if args.iter().any(|a| a == "--details") {
                print!("\n{}", report::markdown_details(&board));
            }
            0
        }
        Err(e) => {
            eprintln!("ragda-bench report: {path}: {e}");
            1
        }
    }
}

/// Combine per-run JSON files into one scoreboard.
///
/// Necessary rather than convenient: subjects are measured separately (an
/// `agda` run takes an hour and needs the cap; a `ragda` sweep takes seconds
/// and does not), so the three-column table only exists once the files are
/// merged. Later files win on a `(workload, subject)` collision, which makes
/// re-measuring one cell a one-line command.
fn cmd_merge(args: &[String]) -> i32 {
    let out = flag(args, "--out");
    let inputs: Vec<&String> = args
        .iter()
        .filter(|a| !a.starts_with("--") && Some((*a).clone()) != out)
        .collect();
    if inputs.is_empty() {
        eprintln!("ragda-bench merge: usage: merge [--out FILE] IN.json …");
        return 2;
    }
    let mut merged: Option<Scoreboard> = None;
    for p in inputs {
        let Ok(text) = std::fs::read_to_string(p) else {
            eprintln!("ragda-bench merge: cannot read {p}");
            return 1;
        };
        let board: Scoreboard = match serde_json::from_str(&text) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("ragda-bench merge: {p}: {e}");
                return 1;
            }
        };
        match &mut merged {
            None => merged = Some(board),
            Some(acc) => {
                // Keep the newest host block: it carries the subject versions,
                // and a later run is the one that knows whether mikan exists.
                if board.generated_unix >= acc.generated_unix {
                    acc.generated_unix = board.generated_unix;
                    if acc.host.mikan_version == "not built" {
                        acc.host.mikan_version = board.host.mikan_version.clone();
                    }
                    if acc.host.ragda_version == "not built" {
                        acc.host.ragda_version = board.host.ragda_version.clone();
                    }
                }
                for o in board.outcomes {
                    acc.outcomes
                        .retain(|e| !(e.workload == o.workload && e.subject == o.subject));
                    acc.outcomes.push(o);
                }
            }
        }
    }
    let mut board = merged.unwrap();
    // Stable order: workloads in the order this harness declares them, then
    // agda, ragda, mikan.
    board.outcomes.sort_by_key(|o| {
        (
            WORKLOADS.iter().position(|w| w.id == o.workload).unwrap_or(999),
            SUBJECTS.iter().position(|s| *s == o.subject).unwrap_or(999),
        )
    });
    let json = serde_json::to_string_pretty(&board).unwrap_or_default();
    match out {
        Some(p) => {
            if let Err(e) = std::fs::write(&p, json + "\n") {
                eprintln!("ragda-bench merge: cannot write {p}: {e}");
                return 1;
            }
            print!("{}", report::markdown(&board));
            eprintln!("wrote {p}");
        }
        None => println!("{json}"),
    }
    0
}

fn cmd_compare(args: &[String]) -> i32 {
    let (Some(a), Some(b)) = (flag(args, "--baseline"), flag(args, "--current")) else {
        eprintln!("ragda-bench compare: --baseline A --current B are required");
        return 2;
    };
    let load = |p: &str| -> Option<Scoreboard> {
        serde_json::from_str(&std::fs::read_to_string(p).ok()?).ok()
    };
    let (Some(base), Some(cur)) = (load(&a), load(&b)) else {
        eprintln!("ragda-bench compare: cannot load both scoreboards");
        return 1;
    };
    let tol = Tolerances {
        rss_percent: flag(args, "--rss-tolerance")
            .and_then(|s| s.parse().ok())
            .unwrap_or(5.0),
        wall_percent: flag(args, "--wall-tolerance")
            .and_then(|s| s.parse().ok())
            .unwrap_or(15.0),
    };
    let (regressions, notes) = report::compare(&base, &cur, &tol);
    for n in &notes {
        println!("note: {n}");
    }
    for r in &regressions {
        println!("REGRESSION: {r}");
    }
    if regressions.is_empty() {
        println!("ok: no regression beyond {}% RSS / {}% wall", tol.rss_percent, tol.wall_percent);
        0
    } else {
        1
    }
}

/// Write an `Everything`-style entry module importing every module under a
/// prefix. §6.2's stdlib entry is generated this way by `GenerateEverything`;
/// this is the same trick for calibrating on a *subset* of a library before
/// committing 10 GiB and an hour to the whole thing.
fn cmd_gen_everything(args: &[String]) -> i32 {
    let (Some(root), Some(out)) = (flag(args, "--root"), flag(args, "--out")) else {
        eprintln!("ragda-bench gen-everything: --root DIR --out FILE [--prefix REL] [--module NAME] [--limit N]");
        return 2;
    };
    let prefix = flag(args, "--prefix").unwrap_or_default();
    let module = flag(args, "--module").unwrap_or_else(|| "Everything".to_owned());
    let limit: usize = flag(args, "--limit")
        .and_then(|s| s.parse().ok())
        .unwrap_or(usize::MAX);
    let root = PathBuf::from(&root);
    let mut mods: Vec<String> = Vec::new();
    for f in source_files(&root.join(&prefix)) {
        let Ok(rel) = f.strip_prefix(&root) else { continue };
        let s = rel.display().to_string();
        let stem = workload::AGDA_EXTENSIONS
            .iter()
            .find_map(|e| s.strip_suffix(*e))
            .unwrap_or(&s);
        if stem.ends_with(&module) {
            continue; // never import ourselves
        }
        mods.push(stem.replace('/', "."));
    }
    mods.sort();
    mods.truncate(limit);
    let mut text = format!(
        "-- Generated by `ragda-bench gen-everything`: {} modules under {}/{}.\n\
         {{-# OPTIONS --no-import-sorts #-}}\nmodule {module} where\n\n",
        mods.len(),
        root.display(),
        prefix
    );
    for m in &mods {
        text.push_str(&format!("import {m}\n"));
    }
    match std::fs::write(&out, text) {
        Ok(()) => {
            println!("{}: {} modules", out, mods.len());
            0
        }
        Err(e) => {
            eprintln!("ragda-bench gen-everything: {out}: {e}");
            1
        }
    }
}

/// Prove the harness measures what it claims: GNU time is found, the cgroup cap
/// exists and bites, and a process with a known footprint is reported at
/// roughly that footprint.
fn cmd_selftest() -> i32 {
    let me = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("ragda-bench"));
    let h = Harness::default();
    let mut bad = 0;

    match &h.time_bin {
        Some(p) => println!("ok   GNU time at {}", p.display()),
        None => {
            println!("FAIL no GNU time found (looked in /run/current-system/sw/bin, /usr/bin, /bin)");
            bad += 1;
        }
    }

    // 512 MiB balloon under a 10G cap: the measured peak must bracket it.
    let spec = RunSpec {
        argv: vec![me.display().to_string(), "__balloon".into(), "512".into()],
        cwd: std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/")),
        cap: Some(Cap::of(DEFAULT_CAP)),
        timeout: Some(Duration::from_secs(120)),
        rts_stats_file: None,
        log_file: None,
        stdout_file: None,
    };
    match h.run(&spec) {
        Ok(r) => {
            let peak = r.peak_for_report().unwrap_or(0);
            let mib = peak / (1 << 20);
            if (450..900).contains(&mib) {
                println!("ok   512 MiB balloon measured at {mib} MiB ({})", r.peak_rss_source);
            } else {
                println!("FAIL 512 MiB balloon measured at {mib} MiB ({})", r.peak_rss_source);
                bad += 1;
            }
            if r.sampled_rss_curve.len() >= 2 {
                println!("ok   RSS curve has {} samples", r.sampled_rss_curve.len());
            } else {
                println!(
                    "WARN RSS curve has {} samples (process too short to sample at 10 Hz)",
                    r.sampled_rss_curve.len()
                );
            }
            if r.cgroup_peak_bytes.is_some() {
                println!("ok   cgroup memory.peak readable");
            } else {
                println!("FAIL cgroup memory.peak unreadable: the cap cannot be verified");
                bad += 1;
            }
        }
        Err(e) => {
            println!("FAIL balloon run: {e}");
            bad += 1;
        }
    }

    // The cap must actually kill. 2 GiB balloon under a 512 MiB cap.
    let spec = RunSpec {
        argv: vec![me.display().to_string(), "__balloon".into(), "2048".into()],
        cwd: std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/")),
        cap: Some(Cap::of("512M")),
        timeout: Some(Duration::from_secs(120)),
        rts_stats_file: None,
        log_file: None,
        stdout_file: None,
    };
    match h.run(&spec) {
        Ok(r) if r.oom_killed > 0 || r.exit_code != Some(0) => {
            println!(
                "ok   the cap bites: 2 GiB under a 512 MiB cap -> exit {:?}, oom_kill={}",
                r.exit_code, r.oom_killed
            );
        }
        Ok(r) => {
            println!(
                "FAIL 2 GiB allocation survived a 512 MiB cap (exit {:?}) — DO NOT run the large workloads",
                r.exit_code
            );
            bad += 1;
        }
        Err(e) => {
            println!("FAIL capped run: {e}");
            bad += 1;
        }
    }

    if bad == 0 {
        println!("\nselftest: all checks passed");
        0
    } else {
        println!("\nselftest: {bad} check(s) failed");
        1
    }
}

/// Touch `n` MiB and hold it. A fixture for `selftest`, not a benchmark: the
/// pages are written so they are resident, not merely reserved.
fn cmd_balloon(args: &[String]) -> i32 {
    let mib: usize = args.first().and_then(|s| s.parse().ok()).unwrap_or(64);
    let mut v: Vec<u8> = Vec::with_capacity(mib * (1 << 20));
    for i in 0..mib * (1 << 20) {
        v.push((i % 251) as u8);
    }
    std::thread::sleep(Duration::from_millis(700));
    // Keep the buffer alive past the sleep.
    std::hint::black_box(&v);
    0
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

fn flag(args: &[String], name: &str) -> Option<String> {
    let mut it = args.iter();
    while let Some(a) = it.next() {
        if a == name {
            return it.next().cloned();
        }
        if let Some(rest) = a.strip_prefix(&format!("{name}=")) {
            return Some(rest.to_owned());
        }
    }
    None
}

fn version_of(bin: &str) -> Option<String> {
    let out = Command::new(bin).arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    Some(
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            .to_owned(),
    )
}

/// Make a subject path absolute.
///
/// Subject binaries are launched with the *workload* as the working directory,
/// so a relative `target/release/ragda` would be resolved against `~/cubical`
/// and fail with exit 127 — which, before this existed, produced a sweep of
/// 30 "successful" 1 MiB runs of nothing. Bare names are left alone so they
/// still resolve on `$PATH`.
fn absolutise(p: &str) -> String {
    if p.contains('/') {
        std::fs::canonicalize(p)
            .map(|q| q.display().to_string())
            .unwrap_or_else(|_| p.to_owned())
    } else {
        p.to_owned()
    }
}

/// `"Agda version 2.9.0"` -> `"2.9.0"`: the directory name Agda uses under
/// `_build`.
fn version_number(version_line: &str) -> Option<String> {
    version_line
        .split_whitespace()
        .find(|w| w.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false))
        .map(str::to_owned)
}

fn help_mentions(bin: &str, needle: &str) -> bool {
    Command::new(bin)
        .arg("--help")
        .output()
        .map(|o| {
            String::from_utf8_lossy(&o.stdout).contains(needle)
                || String::from_utf8_lossy(&o.stderr).contains(needle)
        })
        .unwrap_or(false)
}

/// `"10G"`, `"4.0G"`, `"512M"` in bytes.
fn parse_size(s: &str) -> Option<u64> {
    let s = s.trim();
    let (num, mult) = match s.chars().last()? {
        'G' | 'g' => (&s[..s.len() - 1], 1u64 << 30),
        'M' | 'm' => (&s[..s.len() - 1], 1u64 << 20),
        'K' | 'k' => (&s[..s.len() - 1], 1u64 << 10),
        _ => (s, 1),
    };
    let v: f64 = num.parse().ok()?;
    Some((v * mult as f64) as u64)
}

/// The `+RTS -M` value to use: the workload's declared ceiling if it fits
/// comfortably under the cgroup cap, otherwise 90% of the cap.
///
/// This matters for reading the result. Cubical declares `-M32G`; under a
/// 10 GiB cap that declaration is unusable, so GHC is told `-M9G` and will GC
/// harder instead of being killed — or will die with a heap-overflow, which is
/// a *cleaner* data point than a SIGKILL because it says "needs more than
/// 9 GiB" in words.
fn clamp_rts_max(declared: Option<&str>, cap: &str) -> Option<String> {
    let cap_bytes = parse_size(cap)?;
    let headroom = (cap_bytes as f64 * 0.9) as u64;
    match declared.and_then(parse_size) {
        Some(d) if d <= headroom => declared.map(str::to_owned),
        _ => Some(format!("{}M", headroom / (1 << 20))),
    }
}

fn shell_join(argv: &[String]) -> String {
    argv.iter()
        .map(|a| {
            if a.contains(' ') || a.contains('\n') {
                format!("'{}'", a.replace('\'', "'\\''"))
            } else {
                a.clone()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn now_unix() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn host_info(o: &RunOpts) -> Host {
    Host {
        kernel: std::fs::read_to_string("/proc/sys/kernel/osrelease")
            .unwrap_or_default()
            .trim()
            .to_owned(),
        nproc: std::thread::available_parallelism()
            .map(|n| n.get() as u64)
            .unwrap_or(0),
        mem_total_bytes: std::fs::read_to_string("/proc/meminfo")
            .ok()
            .and_then(|t| {
                t.lines().find_map(|l| {
                    l.strip_prefix("MemTotal:")?
                        .split_whitespace()
                        .next()?
                        .parse::<u64>()
                        .ok()
                        .map(|kb| kb * 1024)
                })
            })
            .unwrap_or(0),
        cap_policy: format!(
            "systemd-run --user --scope -p MemoryMax={} -p MemorySwapMax=0 (hard maximum 12G)",
            o.cap
        ),
        agda_version: version_of(&o.agda).unwrap_or_else(|| "not built".to_owned()),
        mikan_version: o
            .mikan
            .as_deref()
            .and_then(version_of)
            .unwrap_or_else(|| "not built".to_owned()),
        ragda_version: o
            .ragda
            .as_deref()
            .and_then(version_of)
            .unwrap_or_else(|| "not built".to_owned()),
        ragda_commit: Command::new("git")
            .args(["rev-parse", "--short", "HEAD"])
            .output()
            .ok()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
            .unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes_parse() {
        assert_eq!(parse_size("10G"), Some(10 << 30));
        assert_eq!(parse_size("4.0G"), Some(4 << 30));
        assert_eq!(parse_size("512M"), Some(512 << 20));
        assert_eq!(parse_size("nonsense"), None);
    }

    #[test]
    fn the_declared_ceiling_is_clamped_to_the_cap() {
        // stdlib's 4 GiB fits under a 10 GiB cap: honour the declaration.
        assert_eq!(clamp_rts_max(Some("4.0G"), "10G").as_deref(), Some("4.0G"));
        // Cubical's 32 GiB does not: 90% of the cap instead.
        assert_eq!(clamp_rts_max(Some("32G"), "10G").as_deref(), Some("9216M"));
        // ccl's 16 GiB likewise.
        assert_eq!(clamp_rts_max(Some("16G"), "10G").as_deref(), Some("9216M"));
        // No declaration still gets a ceiling: an uncapped GHC under a cgroup
        // cap dies by SIGKILL, which tells you less than a heap overflow does.
        assert_eq!(clamp_rts_max(None, "10G").as_deref(), Some("9216M"));
    }

    #[test]
    fn a_cap_above_the_hard_maximum_is_refused() {
        assert!(parse_size("32G").unwrap() > MAX_CAP_BYTES);
        assert!(parse_size("12G").unwrap() <= MAX_CAP_BYTES);
    }

    #[test]
    fn flags_accept_both_spellings() {
        let args: Vec<String> = ["--json", "a.json", "--rss-tolerance=7"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(flag(&args, "--json").as_deref(), Some("a.json"));
        assert_eq!(flag(&args, "--rss-tolerance").as_deref(), Some("7"));
    }
}
