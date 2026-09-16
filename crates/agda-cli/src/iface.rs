//! `Agda.Interaction.Imports.getStoredInterface`: the decision to use a
//! cached `.agdai`, and the decision to write one.
//!
//! The container and the payload are `agda_tc::serialise`; the file I/O is
//! `agda_driver::interaction::imports`; the staleness *rule* is
//! `agda_driver::interaction::serialise::invalidation`.  What was missing, and
//! is here, is the binary's own decision: when may this run believe a file on
//! disk instead of checking the module, and what does it write when it does
//! check one.
//!
//! # The rule, in one place
//!
//! An interface for the file at `p` may be used iff **all** of:
//!
//! 1. neither `--ignore-interfaces` nor `--ignore-all-interfaces` is in force
//!    (see [`Policy`], and note the deviation there about writing);
//! 2. the file exists, and its 24-byte prefix carries this build's
//!    `FORMAT_ID`;
//! 3. its `HEADER` section carries this build's `SHAPE_HASH`;
//! 4. `prefix.source_hash == hash_text(the current text of p)` — asked twice,
//!    first off the sixteen bytes `driver::probe` reads and then again off the
//!    whole file, because the cheap ask is what stops a full read of a 60-114
//!    KB image in order to learn that the file was edited;
//! 5. its recorded option fingerprint equals [`fingerprint`] of the options,
//!    the dialect and **the binary** this run is;
//! 6. `prefix.full_hash` is the [`full_hash`] of the source hash and the cone
//!    the `OPTIONS` section records — the invariant `serialise::prefix` states
//!    and, until this line existed, nothing enforced;
//! 7. every module in the recorded cone still resolves, **by name, on the
//!    include path in force now**, to a file whose text — *together with the
//!    `flags:` of the `.agda-lib` governing it* — hashes to the recorded
//!    hash.  The library half is there because a cone module's own
//!    `{-# OPTIONS #-}` is inside the text and its library's `flags:` is not,
//!    so without it an edit to a *dependency* project's `.agda-lib` left this
//!    interface looking fresh;
//! 8. every module the writing run looked for and did *not* find still fails
//!    to resolve — see [`Provenance::unresolved`];
//! 9. every section body hashes to what the header's checksum table says;
//! 10. it records a certificate.
//!
//! 1-8 are this module.  9 is `serialise::decode_module_lazy`, which is also
//! what mints the `CertificateRecord` that 10 is about; the ordering is
//! deliberate, because 9 is the expensive one and 1-8 are what makes it worth
//! doing.
//!
//! [`full_hash`]: agda_tc::serialise::hash::full_hash
//!
//! [`Provenance::unresolved`]: agda_tc::serialise::Provenance::unresolved
//!
//! Every one of them is *conservative*: when in doubt, re-type-check.  A wrong
//! "fresh" is a wrong answer and this project's one unacceptable outcome; a
//! wrong "stale" is only slow.
//!
//! # What is checked, and what is assumed
//!
//! Checked, on every load: the format id, the shape hash, **every section
//! checksum**, the source hash, the option fingerprint, the source hash of
//! every module in the recorded cone, the continued absence of every module
//! that was absent when the interface was written, the arena's structural
//! invariants (`ArenaImage::validate`), and the definition index against the
//! blob it indexes into.
//!
//! **Not** checked on this path, since §1.10 phase 2 landed, and stated
//! because an overstated check is worse than a missing one: every tag byte,
//! every index, every varint width and the depth of every boxed recursive
//! tree.  Those are validated *on relocation*, and this path relocates
//! nothing — it reads the certificate and the definition count and stops.  It
//! is sound precisely because nothing is materialised: the tag validation and
//! the `NonZeroU32` guards exist to stop a corrupt image producing a bogus
//! `&[Node]`, and no `Node` is produced.  A caller that does want the
//! definitions goes through `serialise::decode_module` (or
//! `LazyModule::force`), which checks all of it, and which the 21 corruption
//! tests still test.
//!
//! Either way there is no `bytemuck::Pod` and no `transmute` anywhere in the
//! path — the image holds plain `u32`/`u8` — which is what makes it safe to
//! hand a corrupt file to a crate that declares `#![forbid(unsafe_code)]`.
//!
//! Assumed, and stated here because an unstated assumption is the bug:
//!
//! * **The cache directory is not hostile.** Anyone who can write it can forge
//!   an interface, certificate and all. That is upstream's trust model too —
//!   an `.agdai` is a cache, not a signed artefact.
//! * **The option fingerprint is complete.** It is a hash of the `Debug` of
//!   the whole `PragmaOptions` record plus the whole command line's long
//!   option words; see [`fingerprint`] for why that is the *automatically*
//!   complete choice and a hand-kept list of "options that matter" is not.
//! * **A hash collision does not happen.** Two different source texts, or two
//!   different option sets, that collide in 64 bits would be accepted. Both
//!   hashes are `agda_utils::hash`, which has real avalanche; upstream takes
//!   the same risk with a weaker hash.
//! * **A rebuilt binary has a different path, size or mtime.** That is what
//!   [`binary_identity`] compares; a byte-identical rebuild at the same path
//!   and the same mtime would be believed, and would have given the same
//!   answer anyway.
//! * **The cold run and the warm run print the same thing.** Not an
//!   assumption any more, and it was a false one: this entry used to read
//!   "they do, because both print nothing: this build renders no scope warning
//!   and an interface records none". It renders them, and 11 of the 142
//!   `test/Succeed` modules that get an interface printed a warning block cold
//!   and nothing warm. The warm path replays the `WARNINGS` section; see
//!   [`Loaded::warnings`] and `tests/interface_files.rs`'s
//!   `a_module_with_warnings_says_the_same_thing_warm_as_cold`, whose fixture
//!   now has to print something for the test to mean anything.
//!
//!   What is still assumed is narrower: **a warm run's `-v` trace may differ**,
//!   and does, because it describes what *this* run did — "loaded" rather than
//!   "wrote", and each post-pass row marked "(from the interface)". `agda -v`
//!   differs the same way. One corpus case makes it observable without `-v` on
//!   the command line: `test/Succeed/Issue2177`, whose `.flags` is
//!   `-v check.ranges:100`.
//!
//! # Deviations from the Haskell original
//!
//! * **`--ignore-interfaces` suppresses writing too.** Upstream re-checks and
//!   still writes. We do not, because `scripts/score.sh` passes the flag on
//!   all 3852 corpus cases and writing there would put a `_build` tree inside
//!   the reference checkout on every scored sweep. The direction is the safe
//!   one: fewer interfaces is more re-checking.
//! * **The recorded cone is the whole transitive closure**, in resolution
//!   order, with each module's *source* hash — not the direct imports with
//!   their *full* hashes. Upstream's shape lets it check freshness from
//!   16-byte reads of the imports' own interfaces; ours has no interface for
//!   an imported module to read (the cone is still re-elaborated, see
//!   `crate::typecheck::check_cone`), so it hashes their sources directly.
//!   Both have the property that matters — the check fails iff anything in the
//!   cone changed — and ours needs no interface to exist for any module but
//!   this one.
//! * **Only a *certified* module gets an interface.** Upstream writes one
//!   whenever the check succeeded. Here `Verdict::Checked` is strictly
//!   stronger than "nothing objected", and writing on anything weaker is the
//!   wrong accept with a cache in front of it that
//!   `crate::typecheck::check_cone` warns about.

#![cfg(all(feature = "typecheck", feature = "warnings"))]

use std::path::{Path, PathBuf};

use agda_driver::interaction::imports as driver;
use agda_tc::serialise::hash::{hash_text, Hash};
use agda_utils::AbsolutePath;

use crate::options::Invocation;
use crate::typecheck::ConeState;

/// `ignoreInterfaces` / `ignoreAllInterfaces` / `writeInterfaces`, read off
/// the command line.
///
/// Mirrors `agda_driver::interaction::serialise::invalidation::InterfacePolicy`;
/// kept as its own type here because that one is a pure policy record with no
/// idea where a command line is, and this one is the reader.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Policy {
    pub ignore_interfaces: bool,
    pub ignore_all_interfaces: bool,
    pub write_interfaces: bool,
}

impl Policy {
    /// Read the three flags out of the invocation's long option words.
    ///
    /// `crate::options` resolves all three to `Effect::Vacuous`, which was
    /// exactly right while no interface was ever read or written and is now
    /// exactly wrong; the words themselves are kept verbatim in
    /// `RagdaOptions::option_words`, so this reads them from there rather than
    /// making `crate::options` — which another concern owns — grow a field.
    #[must_use]
    pub fn read(inv: &Invocation) -> Policy {
        let has = |w: &str| inv.ragda.option_words.iter().any(|o| o == w);
        Policy {
            ignore_interfaces: has("--ignore-interfaces"),
            ignore_all_interfaces: has("--ignore-all-interfaces"),
            write_interfaces: !has("--no-write-interfaces"),
        }
    }
    /// May this run *read* an interface, ignoring the builtin exemption?
    ///
    /// Prefer [`Policy::reads_module`], which is what upstream actually does.
    /// This stays for callers with no path in hand.
    #[must_use]
    pub fn reads(self) -> bool {
        !self.ignore_interfaces && !self.ignore_all_interfaces
    }

    /// May this run read the interface *of this file*?
    ///
    /// `Imports.hs:1030`, `loadInterfaceFile`:
    ///
    /// ```haskell
    /// whenM ignoreAllInterfaces $
    ///   throwError "we're ignoring all interface files"
    ///
    /// whenM ignoreInterfaces $
    ///   whenNothingM (isBuiltinModule fi) $
    ///       throwError "we're ignoring non-builtin interface files"
    /// ```
    ///
    /// The two flags are **not** the same question.
    /// `--ignore-all-interfaces` refuses every interface; `--ignore-interfaces`
    /// refuses only the ones that are *not* builtin modules, and keeps reading
    /// the prim library's.
    ///
    /// `isBuiltinModule` is a lookup in `lensBuiltinModuleIds`
    /// (`Monad/State.hs:412`), populated from `builtinModules` -- the set of
    /// every file in the prim library -- so the predicate asked of a path is
    /// "does this live under `lib/prim`".
    ///
    /// # Why this is not a shortcut
    ///
    /// Nothing about validation changes: upstream runs `checkSourceHashET`
    /// immediately after this gate, and so does [`load`], which still applies
    /// every staleness condition including the option fingerprint and each
    /// section checksum. This decides only *whether to look*, not whether to
    /// trust what is found.
    ///
    /// # What it was costing
    ///
    /// Measured 2026-09-16 on `Issue2159`: re-checking the prim library costs
    /// **0.37 s and 92.8 MB**, against **0.00 s and 7.2 MB** when the
    /// interfaces are reused. `scripts/score.sh` passes `--ignore-interfaces`,
    /// so all 4375 of its cases were paying that. It is also why `hyperfine` in
    /// `test/Succeed` showed `mikan` 3.27x faster than ragda, while the same
    /// comparison with nobody's builtins cached showed ragda 6.25x faster than
    /// `mikan` -- ragda was doing strictly more work. See `docs/bench/`.
    #[must_use]
    pub fn reads_module(self, input: &Path) -> bool {
        if self.ignore_all_interfaces {
            return false;
        }
        if self.ignore_interfaces {
            return crate::pipeline::is_builtin_module_path(input);
        }
        true
    }


    /// May this run *write* one?  See the deviation note in the module
    /// documentation for why `--ignore-interfaces` is on this side too.
    #[must_use]
    pub fn writes(self) -> bool {
        self.write_interfaces && self.reads()
    }
}

/* -------------------------------------------------------------------------- */
/* The option fingerprint                                                     */
/* -------------------------------------------------------------------------- */

/// A 64-bit fingerprint of everything outside the byte format that an
/// interface's validity depends on: the options, the dialect, the binary.
///
/// # Why the `Debug` of the record and not a field list
///
/// `recheckBecausePragmaOptionsChanged` is `blankOut used /= blankOut current`
/// — *structural equality of the whole record* with a short list of
/// display-only fields blanked — and the invalidation module explains at
/// length why that is the right way round: a new option is invalidating by
/// default and only becomes non-invalidating when someone deliberately blanks
/// it. Getting it backwards is upstream issue #2487.
///
/// A hand-written `h = mix(h, opts.safe); h = mix(h, opts.without_k); …` would
/// get it backwards, because a field added to `PragmaOptions` and forgotten
/// here is silently non-invalidating. Hashing the derived `Debug` cannot be
/// forgotten: the derive prints every field, so adding one changes the string
/// and therefore the fingerprint, with no maintenance and no possibility of an
/// omission. It costs one formatting pass per run, on a struct of scalars.
///
/// The dialect and the binary's own version go in the same hash because they
/// answer the same question — "would this build have checked the module the
/// same way?" — and separating them would only mean two comparisons.
///
/// The command line's long option words are folded in verbatim as well. They
/// are a *superset* of what matters (they include `--include-path`, which
/// cannot change what a module means given that the cone is checked by name
/// and hash anyway), so this over-invalidates rather than under-invalidates,
/// which is the direction the whole module leans.
#[must_use]
pub fn fingerprint(inv: &Invocation, opts: &crate::pipeline::TcOptions) -> u64 {
    use agda_utils::hash::{combine_word, hash_text as h};
    // Not `blank_out`'d: `agda_tc::monad::PragmaOptions` is already the
    // *projection* of the driver's record onto the fields the type checker
    // reads, so the display-only fields upstream blanks are not in it. Blanking
    // again would be a no-op with a maintenance burden.
    let mut acc = h(&format!("{opts:?}"));
    acc = combine_word(acc, h(&format!("{:?}", agda_tc::dialect::DialectPolicy::agda())));
    acc = combine_word(acc, h(concat!("ragda ", env!("CARGO_PKG_VERSION"))));
    acc = combine_word(acc, binary_identity());
    for w in &inv.ragda.option_words {
        acc = combine_word(acc, h(w));
    }
    acc
}

/// Which build of `ragda` this is.
///
/// # Why the crate version is not enough, and why this is not paranoia
///
/// `CARGO_PKG_VERSION` is `0.1.0` and has been for the life of the port, so on
/// its own it says only "some ragda". That is a live hazard in *this*
/// repository's own workflow, not a hypothetical one: an agent edits
/// `agda-tc/src/rules/`, rebuilds, and runs `scripts/score.sh`, whose
/// `run_case` does **not** pass `--ignore-interfaces`. Every `Succeed` case
/// that wrote an interface on the previous sweep would then be answered out of
/// that interface — by the *old* checker's certificate — and a regression the
/// edit introduced would not appear in the score. A wrong accept, arrived at
/// through the build system.
///
/// So the fingerprint includes the executable's own identity: its path, its
/// size and its modification time. That is one `stat`, it changes on every
/// rebuild including a no-op one (which is the conservative direction: a
/// spurious re-check is only slow), and it is the same question `make` asks.
///
/// A content hash of the executable would be stronger and costs a 30 MB read
/// on every invocation of a program whose whole point here is that a warm run
/// takes a millisecond. The stat is the right trade; a build that produces a
/// byte-identical binary at the same path *and* the same mtime is one that
/// would have produced the same answer anyway.
///
/// If the executable cannot be located at all, this returns a constant that is
/// deliberately *not* zero and deliberately the same every time — the
/// alternative, a random value, would make every interface unreadable and hide
/// the failure. Anything that cannot find its own binary has larger problems.
fn binary_identity() -> u64 {
    use agda_utils::hash::{combine_word, hash_text};
    let Ok(exe) = std::env::current_exe() else {
        return hash_text("ragda: no current_exe");
    };
    let mut acc = hash_text(&exe.to_string_lossy());
    if let Ok(md) = std::fs::metadata(&exe) {
        acc = combine_word(acc, md.len());
        if let Ok(t) = md.modified() {
            if let Ok(d) = t.duration_since(std::time::UNIX_EPOCH) {
                acc = combine_word(acc, d.as_nanos() as u64);
            }
        }
    }
    acc
}

/* -------------------------------------------------------------------------- */
/* Where the cache lives                                                      */
/* -------------------------------------------------------------------------- */

/// The directory this run keeps interfaces in, or `None` if it has none.
///
/// `$RAGDA_IFACE_DIR` if set, else `_build` beside the source file. Upstream
/// picks the project root's `_build/<version>/agda`; we have no library reader
/// and therefore no project root, so the source's own directory is the closest
/// honest equivalent, and the environment variable exists so a benchmark can
/// keep the cache off a read-only or shared tree.
///
/// The `<version>` component is [`driver::interface_path`]'s job and is the
/// container's `FORMAT_ID`, so a format bump moves the whole directory instead
/// of leaving a generation of files to be individually rejected.
#[must_use]
pub fn cache_root(source: &Path) -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("RAGDA_IFACE_DIR") {
        return Some(PathBuf::from(d));
    }
    Some(source.parent()?.join("_build"))
}

/// Where the interface for `source` lives.
#[must_use]
pub fn path_for(source: &Path) -> PathBuf {
    driver::interface_path(cache_root(source).as_deref(), source)
}

/* -------------------------------------------------------------------------- */
/* The cone                                                                   */
/* -------------------------------------------------------------------------- */

/// `iImportedModules` as this build records it: the whole resolved cone, in
/// resolution order, with each module's staleness hash — its source text and
/// the `flags:` its project library contributed.  See
/// [`crate::imports::Imported::source_hash`].
#[must_use]
pub fn cone_of(imported: &[crate::imports::Imported]) -> Vec<(String, Hash)> {
    imported
        .iter()
        .map(|m| (m.name.clone(), m.source_hash))
        .collect()
}

/// Does every module in a recorded cone still resolve to a file with that
/// text?
///
/// Resolution is **by name**, through a [`crate::imports::FileImports`] built
/// from the include path in force now. Checking the recorded *path* instead
/// would be the one wrong answer available here: a changed `-i` order makes
/// the same name resolve to a different file, and a path-keyed check would
/// hash the old file, find it unchanged, and accept a module that was checked
/// against different code.
fn cone_is_current(
    inv: &Invocation,
    input: &Path,
    module_name: &agda_syntax::concrete::name::QName,
    recorded: &[(String, Hash)],
    unresolved: &[String],
) -> Result<(), String> {
    let resolver = crate::imports::FileImports::new(&inv.agda.include_paths, input, module_name);
    // The other half of `crate::imports::Imported::source_hash`: a cone
    // module's project `.agda-lib` is not a file this loop reads, so its
    // `flags:` has to be hashed in explicitly or an edit to it leaves this
    // interface looking fresh.  Computed with the *same* function the cone
    // record was built with, which is what makes the two agree.
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut lib_cache = agda_driver::interaction::library::base::LibCache::new();
    for (name, want) in recorded {
        let Some(p) = resolver.locate_dotted(name) else {
            return Err(format!("{name} is no longer on the include path"));
        };
        let Ok(bytes) = std::fs::read(&p) else {
            return Err(format!("{name} ({}) could not be read", p.display()));
        };
        let Some(text) = agda_utils::utf8::decode_text(&bytes) else {
            return Err(format!("{name} ({}) is not UTF-8", p.display()));
        };
        let flags = crate::libraries::library_flags_digest_of(
            inv.agda.use_libs,
            &cwd,
            &p,
            &mut lib_cache,
        );
        if agda_utils::hash::combine_word(hash_text(&text), flags) != *want {
            return Err(format!("{name} has changed"));
        }
    }
    // The other half, and the one that is easy to forget: a module that
    // *failed* to load is also part of what the file was checked against. The
    // live case is `Agda.Primitive`, which `importPrimitives` probes for on
    // every file and synthesises when it is absent; a module checked against a
    // synthesised `Agda.Primitive` is not the module you get once the real one
    // is on the include path. No file is read here — only looked for.
    for name in unresolved {
        if resolver.locate_dotted(name).is_some() {
            return Err(format!(
                "{name} did not resolve when this interface was written and \
                 does now"
            ));
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Loading                                                                    */
/* -------------------------------------------------------------------------- */

/// Why a cached interface was not used, for `-v import.iface:5`.
///
/// Every variant is a *refusal to believe*, and the run continues by checking
/// the module. There is deliberately no variant meaning "use it anyway".
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stale {
    /// `--ignore-interfaces` or `--ignore-all-interfaces`.
    Ignored,
    /// No such file.
    Absent,
    /// The file could not be read, parsed as an image, or is not ours.
    Unusable(String),
    /// The module's own source changed.
    SourceChanged,
    /// The options, the dialect or the binary changed.
    OptionsChanged,
    /// Something in the dependency cone changed.
    ConeChanged(String),
    /// The image is well-formed, current, and records no certificate. Loading
    /// it would be an accept nobody ever issued.
    NotCertified,
}

impl Stale {
    #[must_use]
    pub fn reason(&self) -> String {
        match self {
            Stale::Ignored => "interfaces are being ignored".to_owned(),
            Stale::Absent => "no interface file".to_owned(),
            Stale::Unusable(w) => format!("the interface could not be used: {w}"),
            Stale::SourceChanged => "the source has changed".to_owned(),
            Stale::OptionsChanged => {
                "the options, the dialect or the binary have changed".to_owned()
            }
            Stale::ConeChanged(w) => format!("the dependency cone has changed: {w}"),
            Stale::NotCertified => {
                "the interface records no certificate, so the module it \
                 describes was never accepted"
                    .to_owned()
            }
        }
    }
}

/// What a successful load produced.
pub struct Loaded {
    /// The verdict the image licenses. Always [`crate::typecheck::Verdict::Checked`]
    /// — a load that could not license one is a [`Stale`] instead.
    pub verdict: crate::typecheck::Verdict,
    /// Definitions relocated into the arena, for `-v1`.
    pub definitions: usize,
    /// The image's size on disk, for the benchmark.
    pub bytes: usize,
    /// What the writing run printed, rendered, or `""`.
    ///
    /// The warm path's whole stdout. It is not a diagnostic and not optional:
    /// 11 of the 142 `test/Succeed` modules that get an interface print a
    /// warning block, each has a `.warn` golden that records it, and a warm run
    /// that returned an empty stdout for all 142 printed less than the cold run
    /// for those 11 -- measured, not hypothesised.
    ///
    /// The module documentation used to assert the opposite ("both print
    /// nothing: this build renders no scope warning") and
    /// `tests/interface_files.rs` asserted it on a fixture whose warning
    /// `warnings::on_success` filters out, so the test compared "" with "".
    /// `a_module_with_warnings_says_the_same_thing_warm_as_cold` now guards on
    /// the output rather than on the AST dump, and
    /// `a_warning_replayed_from_the_interface_is_the_cold_runs_own_bytes`
    /// checks that the replay comes from the image rather than from the warm
    /// path re-deriving the text.
    pub warnings: String,
}

/// Try to answer for this file out of its interface.
///
/// Returns `Err(Stale)` for every reason not to, which the caller reports and
/// then ignores by checking the module. The nine conditions in the module
/// documentation are applied in that order, cheapest first: the expensive one
/// -- `decode_module`, which relocates the whole arena and checks every
/// checksum -- runs only after the seven cheap ones have passed.
pub fn load(
    inv: &Invocation,
    input: &Path,
    module_name: &agda_syntax::concrete::name::QName,
    source: &str,
    opts: &crate::pipeline::TcOptions,
) -> Result<Loaded, Stale> {
    if !Policy::read(inv).reads_module(input) {
        return Err(Stale::Ignored);
    }
    let path = path_for(input);
    if !path.is_file() {
        return Err(Stale::Absent);
    }

    // 4, cheaply: `getInterfaceFileHashes`, which is sixteen bytes at offset
    // zero and nothing else.
    //
    // This is what `prefix::probe_hashes` and `driver::probe` were written for
    // and what the prefix's byte-for-byte-upstream layout exists to make
    // possible, and until now neither had a caller: `load` read the *whole*
    // file and then asked `read_probe` for the same two hashes. On the common
    // miss -- the source was edited, which is every save in an editor loop --
    // that was a full read of a median 60-114 KB image (447 KB at the tail) to
    // learn what byte 0 already said.
    //
    // It can only ever make the answer "stale": a match here is no evidence of
    // anything, because these sixteen bytes carry no checksum, and the full
    // read below re-reads and re-checks them.
    let source_hash = hash_text(source);
    match driver::probe(&path) {
        Err(e) => return Err(Stale::Unusable(e.to_string())),
        Ok(None) => return Err(Stale::Unusable("shorter than the prefix".to_owned())),
        Ok(Some((sh, _fh))) if sh != source_hash => return Err(Stale::SourceChanged),
        Ok(Some(_)) => {}
    }

    let bytes = std::fs::read(&path).map_err(|e| Stale::Unusable(e.to_string()))?;

    // 2, 3, 4, 5, 6, 7, 8: the cheap half, off the prefix and two small sections. No
    // checksum is verified here, which is why nothing believed on the strength
    // of it can be an *accept* — every one of these can only make the answer
    // "stale".
    let probe = agda_tc::serialise::read_probe(&bytes)
        .map_err(|e| Stale::Unusable(e.to_string()))?;
    if probe.header.source_hash != source_hash {
        return Err(Stale::SourceChanged);
    }
    if probe.options_hash != fingerprint(inv, opts) {
        return Err(Stale::OptionsChanged);
    }
    // `iFullHash`, which was written on every interface this build has ever
    // produced and read by nothing.
    //
    // `serialise::prefix`'s invariants section states it as a property of the
    // format -- "`full_hash` in the prefix equals `hash::full_hash(source_hash,
    // imported module hashes)` of the interface in the body ... a file where
    // they disagree is corrupt and must be rejected" -- and no code anywhere
    // rejected one. A comment-asserted safety property with no enforcement is
    // the failure mode this file's own documentation warns about, so here is
    // the enforcement.
    //
    // It is *not* upstream's use of the field. Upstream recurses: a module's
    // full hash is compared against the full hashes its imports' prefixes
    // report, which decides staleness transitively in sixteen bytes per module.
    // This build cannot do that, because `cone_is_current` below re-reads and
    // re-hashes each cone module's **source** rather than consulting its
    // interface -- a strictly stronger check that costs strictly more, and one
    // that makes `full_hash` redundant *as a staleness test*. What is left for
    // it is integrity: the prefix and the `OPTIONS` section are written by two
    // different pieces of code from the same cone, so a disagreement means the
    // file is not the file either of them thought it was writing.
    //
    // The prefix carries no checksum -- it cannot, it is what a checksum would
    // have to be read before -- so this is a consistency test between two
    // unverified reads, and like every other test on this path it can only
    // produce "stale".
    let want_full = agda_tc::serialise::hash::full_hash(
        probe.header.source_hash,
        probe.imported_modules.iter().map(|(_, h)| *h),
    );
    if probe.header.full_hash != want_full {
        return Err(Stale::Unusable(
            "the prefix's iFullHash does not match the cone the OPTIONS \
             section records"
                .to_owned(),
        ));
    }
    cone_is_current(
        inv,
        input,
        module_name,
        &probe.imported_modules,
        &probe.unresolved,
    )
    .map_err(Stale::ConeChanged)?;

    // 9: the format id, the shape hash and every section checksum. This is also
    // the only thing in the program that can mint a `CertificateRecord`.
    //
    // §1.10 phase 2: `decode_module_lazy`, not `decode_module`. What this
    // function needs from the image is the certificate and a definition count;
    // the definitions themselves were relocated into a `Terms` that went out of
    // scope four lines later, unread. That dead relocation was the *entire*
    // marginal memory cost of a warm load -- measured at ~29 bytes resident per
    // byte of image, so a 447 KB interface cost 13 MB to decode and discard.
    // The lazy load runs the same three checks that gate a certificate and
    // materialises nothing; see `serialise::LazyModule` for why those three are
    // the ones that matter here.
    let bytes_len = bytes.len();
    let decoded = agda_tc::serialise::decode_module_lazy(bytes)
        .map_err(|e| Stale::Unusable(e.to_string()))?;

    // The cheap probe read these from unverified bytes; `decode_module` read
    // them again from bytes whose checksum has now been checked. Re-asserting
    // is not paranoia for its own sake: if the two disagree then the header's
    // checksum table and the section it describes disagree, and the file is
    // exactly the kind of near-miss a checksum exists to catch.
    if decoded.header.source_hash != source_hash
        || decoded.options_hash != fingerprint(inv, opts)
        || decoded.imported_modules != probe.imported_modules
        || decoded.unresolved != probe.unresolved
    {
        return Err(Stale::Unusable(
            "the verified header disagrees with the probe".to_owned(),
        ));
    }

    // 10.
    let Some(rec) = decoded.certificate.as_ref() else {
        return Err(Stale::NotCertified);
    };
    Ok(Loaded {
        verdict: crate::typecheck::verdict_from_interface(rec),
        definitions: decoded.def_count,
        bytes: bytes_len,
        // Read from the `WARNINGS` section by `pass_the_gates`, i.e. after
        // every section checksum, which is what makes it safe to put on a
        // terminal.
        warnings: decoded.warnings,
    })
}

/* -------------------------------------------------------------------------- */
/* Writing                                                                    */
/* -------------------------------------------------------------------------- */

/// Write the interface for a module that **certified**.
///
/// The certificate is not an argument this function can be given without
/// having one: it is borrowed out of the `Verdict::Checked` the caller is
/// holding, and there is no other way to reach `Certificate::rows`.
///
/// A failure is never fatal and never changes the verdict. The module checked;
/// the cache is an optimisation, and a full disk or a read-only tree is not a
/// type error. It is returned so `-v1` can say so.
///
/// Nine parameters, and they stay nine: every one is a *fact recorded in the
/// image*, and `driver::Writing`'s doc says why none of them may be defaulted.
/// Bundling them into a struct here would only move the list.
#[allow(clippy::too_many_arguments)]
pub fn write(
    inv: &Invocation,
    input: &Path,
    source: &str,
    module: &agda_syntax::abstract_syntax::name::ModuleName,
    cone: &[(String, Hash)],
    unresolved: &[String],
    opts: &crate::pipeline::TcOptions,
    state: &ConeState,
    certificate_rows: &[String],
    warnings: &str,
) -> Result<driver::Written, String> {
    if !Policy::read(inv).writes() {
        return Err("not writing interfaces".to_owned());
    }
    let path = path_for(input);
    let defs = state.own_definitions();
    driver::write_interface(
        &path,
        &state.state,
        &driver::Writing {
            module,
            source,
            imported: cone,
            unresolved,
            options_hash: fingerprint(inv, opts),
            certificate: Some(certificate_rows),
            warnings,
            defs: &defs,
        },
    )
    .map_err(|e| e.to_string())
}

/// `AbsolutePath` for a path we already know is one, for diagnostics.
#[must_use]
pub fn show(p: &Path) -> String {
    AbsolutePath::new(p).map_or_else(|_| p.display().to_string(), |a| a.as_str().to_owned())
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    fn an_invocation(words: &[&str]) -> Invocation {
        let mut inv = Invocation {
            agda: Default::default(),
            ragda: Default::default(),
            backends: Default::default(),
        };
        inv.ragda.option_words = words.iter().map(|s| (*s).to_owned()).collect();
        inv
    }

    #[test]
    fn the_corpus_flag_stops_both_reading_and_writing() {
        // `scripts/score.sh` passes `--ignore-interfaces` on every one of the
        // 3852 Succeed/Fail cases. If that did not also stop writing, a scored
        // sweep would leave a `_build` tree in the reference checkout.
        let p = Policy::read(&an_invocation(&["--ignore-interfaces"]));
        assert!(!p.reads());
        assert!(!p.writes());

        let p = Policy::read(&an_invocation(&["--ignore-all-interfaces"]));
        assert!(!p.reads());
        assert!(!p.writes());

        let p = Policy::read(&an_invocation(&["--no-write-interfaces"]));
        assert!(p.reads(), "--no-write-interfaces does not stop reading");
        assert!(!p.writes());

        let p = Policy::read(&an_invocation(&[]));
        assert!(p.reads() && p.writes(), "the default is both");
    }

    /// `--ignore-interfaces` exempts builtin modules; `--ignore-all-interfaces`
    /// does not.  `Imports.hs:1030`'s two `whenM`s, pinned as a pair.
    ///
    /// This is a *must-fail* test in the useful direction: collapse
    /// `reads_module` back into `reads` and the first assertion fails, because
    /// the whole point is that the two flags answer differently for a path
    /// under `lib/prim`.
    #[test]
    fn ignore_interfaces_exempts_builtins_and_ignore_all_does_not() {
        let prim = std::path::Path::new(
            "/home/steven/agda/src/data/lib/prim/Agda/Builtin/Nat.agda",
        );
        let user = std::path::Path::new("/home/steven/agda/test/Succeed/Issue1.agda");

        let p = Policy::read(&an_invocation(&["--ignore-interfaces"]));
        assert!(
            p.reads_module(prim),
            "--ignore-interfaces must keep reading builtin interfaces \
             (Imports.hs:1030 `whenNothingM (isBuiltinModule fi)`)"
        );
        assert!(
            !p.reads_module(user),
            "--ignore-interfaces must still refuse a non-builtin interface"
        );

        let p = Policy::read(&an_invocation(&["--ignore-all-interfaces"]));
        assert!(
            !p.reads_module(prim),
            "--ignore-all-interfaces refuses EVERY interface, builtins included"
        );
        assert!(!p.reads_module(user));

        // The default reads both.
        let p = Policy::read(&an_invocation(&[]));
        assert!(p.reads_module(prim) && p.reads_module(user));
    }

    #[test]
    fn the_fingerprint_separates_option_sets() {
        let inv = an_invocation(&[]);
        let base = crate::pipeline::TcOptions::default();
        let mut other = base.clone();
        other.prop = !other.prop;
        assert_ne!(
            fingerprint(&inv, &base),
            fingerprint(&inv, &other),
            "--prop did not change the fingerprint"
        );
    }

    #[test]
    fn the_fingerprint_separates_command_lines() {
        let base = crate::pipeline::TcOptions::default();
        assert_ne!(
            fingerprint(&an_invocation(&[]), &base),
            fingerprint(&an_invocation(&["--double-check"]), &base),
        );
        // Order is part of the command line, so it is part of the fingerprint.
        assert_ne!(
            fingerprint(&an_invocation(&["--a", "--b"]), &base),
            fingerprint(&an_invocation(&["--b", "--a"]), &base),
        );
    }

    #[test]
    fn the_fingerprint_separates_builds() {
        // `scripts/score.sh`'s `run_case` does not pass `--ignore-interfaces`,
        // so a rebuilt binary that reused the previous build's interfaces would
        // score a regression as a pass.  The executable's identity is in the
        // hash for exactly that reason.
        let base = crate::pipeline::TcOptions::default();
        let inv = an_invocation(&[]);
        let with = fingerprint(&inv, &base);
        // `binary_identity` is a pure function of `current_exe`, so the only
        // way to check that it *contributes* is to check that removing it
        // changes the answer.
        let without = {
            use agda_utils::hash::{combine_word, hash_text as h};
            let mut acc = h(&format!("{base:?}"));
            acc = combine_word(
                acc,
                h(&format!("{:?}", agda_tc::dialect::DialectPolicy::agda())),
            );
            acc = combine_word(acc, h(concat!("ragda ", env!("CARGO_PKG_VERSION"))));
            acc
        };
        assert_ne!(with, without, "the binary's identity is not in the hash");
        assert_ne!(binary_identity(), 0);
    }

    #[test]
    fn the_fingerprint_is_deterministic() {
        // If it were not, every interface would be stale on the next run:
        // safe, but it would make the whole subsystem useless and the
        // benchmark meaningless.
        let inv = an_invocation(&["--safe"]);
        let o = crate::pipeline::TcOptions::default();
        assert_eq!(fingerprint(&inv, &o), fingerprint(&inv, &o));
    }

    #[test]
    fn the_cache_is_keyed_by_format_generation() {
        let root = std::env::temp_dir();
        std::env::set_var("RAGDA_IFACE_DIR", &root);
        let p = path_for(Path::new("/src/M.agda"));
        std::env::remove_var("RAGDA_IFACE_DIR");
        let s = p.to_string_lossy().into_owned();
        assert!(
            s.contains(&format!("{:x}", agda_tc::serialise::prefix::FORMAT_ID)),
            "{s} is not keyed by the format id"
        );
        assert!(s.ends_with(".agdai"), "{s}");
        // Keyed by the *whole* source path, not the basename: with a shared
        // build root every `Nat.agda` in a corpus would otherwise land on one
        // name and the cache would thrash to zero.
        let other = {
            std::env::set_var("RAGDA_IFACE_DIR", &root);
            let p = path_for(Path::new("/elsewhere/M.agda"));
            std::env::remove_var("RAGDA_IFACE_DIR");
            p
        };
        assert_ne!(p, other, "two different M.agda got the same cache entry");
    }
}
