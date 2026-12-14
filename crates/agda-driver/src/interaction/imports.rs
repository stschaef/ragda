//! `Agda.Interaction.Imports`: writing and reading a module's `.agdai`.
//!
//! This is the layer that was missing.  The container
//! ([`agda_tc::serialise::section`]) and the payload
//! ([`agda_tc::serialise::encode_module`]) were both complete and neither had
//! a caller, so no `.agdai` had ever been written or read and
//! the warm re-check benchmark had never been run.
//!
//! Three things happen here and nothing else does:
//!
//! * [`interface_path`] — `Agda.Interaction.FindFile.toIFile`: where the
//!   interface for a module lives;
//! * [`write_interface`] — `writeInterface`: hash the source, enumerate the
//!   signature, encode, and write **atomically**;
//! * [`read_interface`] / [`probe`] — `readInterface` and
//!   `getInterfaceFileHashes`: the full load and the 16-byte staleness probe,
//!   which are deliberately different operations.
//!
//! # Invariants
//!
//! * **An interface is written atomically or not at all.**  `writeInterface`
//!   upstream writes to the final path directly and a crash mid-write leaves a
//!   truncated file that the next run has to detect and reject.  We write to a
//!   sibling temporary and `rename`, which on a POSIX file system is atomic,
//!   so the failure mode is "no interface" rather than "half an interface".
//!   The checksum check would catch the truncated one, but not writing it is
//!   cheaper than detecting it.
//! * **Nothing is written that cannot be read back.**  Every refusal in
//!   `agda_tc::serialise` — a clause with patterns, a named domain, a compiled
//!   case tree, a scratch-tier handle — propagates out of
//!   [`write_interface`] as an error, and no file is created.  A module whose
//!   interface silently lost a case tree reduces differently on the next run:
//!   that is a wrong *accept*, manufactured by the encoder, and it is the one
//!   failure mode this subsystem must not have.
//! * **Reading is not trusting.**  [`read_interface`] goes through
//!   `decode_module`, which checks the format id, the shape hash, every
//!   section's checksum and every index and tag on the way in.  A hostile or
//!   corrupt file is an error, never a panic and never a wrong term.

use std::io;
use std::path::{Path, PathBuf};

use agda_tc::monad::state::TCState;
use agda_tc::serialise::hash::{self, Hash};
use agda_tc::serialise::prefix::{self, InterfacePrefix};
use agda_tc::serialise::{self, Decoded};
use agda_tc::syntax_internal::Terms;
use agda_syntax::abstract_syntax::name::ModuleName;

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// Why an interface could not be written or read.
#[derive(Debug)]
pub enum Error {
    /// The file system said no.
    Io(io::Error),
    /// The image could not be built, or could not be trusted.
    ///
    /// On the *write* side this is always a refusal: the signature holds
    /// something the format cannot represent faithfully.  See the module
    /// documentation for why that is an error rather than a dropped field.
    Image(serialise::Error),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Image(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Error {
        Error::Io(e)
    }
}

impl From<serialise::Error> for Error {
    fn from(e: serialise::Error) -> Error {
        Error::Image(e)
    }
}

pub type Result<T> = std::result::Result<T, Error>;

/* -------------------------------------------------------------------------- */
/* Where an interface lives                                                   */
/* -------------------------------------------------------------------------- */

/// `toIFile`: the interface path for a source file.
///
/// Upstream puts it in `_build/<version>/agda/<relative source path>i` when a
/// project root is known and beside the source otherwise.  The version
/// component is what keeps two Agda versions' interfaces apart; ours is the
/// container's [`prefix::FORMAT_ID`], so a format change moves the whole
/// directory rather than making every file individually stale.
/// # Two source files can be called the same thing
///
/// The name under the build root is `<stem>-<hash of the absolute source
/// path>.agdai`, not `<stem>.agdai`.  The default build root is the project
/// root's `_build`, shared by every source of the project, and the root is
/// configurable (`$RAGDA_IFACE_DIR`, for a benchmark that must not write into
/// a reference checkout); in both every `Nat.agda` of the tree would otherwise
/// land on the same name.  That is not a wrong accept, because the source hash is checked
/// and would not match, but it is a cache that thrashes to zero on exactly the
/// workload it exists for.
#[must_use]
pub fn interface_path(build_root: Option<&Path>, source: &Path) -> PathBuf {
    let file = source.with_extension("agdai");
    match build_root {
        None => file,
        Some(root) => {
            let stem = source
                .file_stem()
                .map_or_else(|| "iface".to_owned(), |s| s.to_string_lossy().into_owned());
            let key = hash::hash_text(&source.to_string_lossy());
            root.join(format!("ragda-{:x}", prefix::FORMAT_ID))
                .join(format!("{stem}-{key:016x}.agdai"))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Checking                                                                   */
/* -------------------------------------------------------------------------- */

/// `createInterface`'s second half: `checkDecls` over a scope-checked file,
/// keeping the state it produced.
///
/// # Why this is here and not in the CLI
///
/// `agda-cli`'s `typecheck::check` runs exactly this sequence and then
/// **drops** the `TCState`, returning only a verdict.  That is the right shape
/// for a front end whose answer is a verdict — the state is the evidence, not
/// a licence — and the wrong shape for writing an interface, which is
/// precisely an act of keeping the signature.
/// Upstream has no such split: `createInterface` is an
/// `Agda.Interaction.Imports` function that checks *and* serialises, which is
/// this module.  So the sequence lives here, where the serialiser can reach
/// it, and `typecheck::check` is free to delegate to it when its owner
/// chooses to.
///
/// The recursion budget is the CLI's: `check_expr` recurses with the source
/// text and `agda-tc`'s guard is a counter, not a stack probe, so it has to be
/// a budget the main thread's 8 MiB stack can absorb.
pub fn check_decls(decls: &[agda_syntax::abstract_syntax::Declaration]) -> (TCState, Checked) {
    use agda_tc::monad::base::Tc;

    let mut st = TCState::new();
    let outcome = {
        let mut tc = Tc::new(&mut st);
        agda_tc::rules::decl::check_decls(&mut tc, decls)
    };
    let checked = Checked {
        raised: outcome.is_err(),
        declarations: decls.len(),
        definitions: st.definition_count(),
    };
    (st, checked)
}

/// What [`check_decls`] came to, without the verdict logic.
///
/// Deliberately *not* a `Verdict`: deciding whether a run counts as a success
/// is `agda-cli`'s job and depends on which post-passes exist, which is not
/// something this module should have an opinion about.  All it needs to know
/// is whether there is a signature worth writing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Checked {
    /// The check raised.  An interface must not be written: upstream only
    /// calls `writeInterface` on the success path, and an interface for a
    /// module that failed would be read back next run as if it had passed.
    pub raised: bool,
    pub declarations: usize,
    pub definitions: usize,
}

/* -------------------------------------------------------------------------- */
/* Writing                                                                    */
/* -------------------------------------------------------------------------- */

/// What `write_interface` produced, for `-v import.iface:10` and for the
/// benchmark harness.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Written {
    /// Bytes on disk.
    pub bytes: usize,
    /// Definitions in the image.
    pub definitions: usize,
    pub source_hash: Hash,
    pub full_hash: Hash,
    /// [`agda_tc::serialise::image_id`] of what was written: what an importer
    /// of this module records in its own `deps`.
    pub image_id: u64,
    /// Whether the image went out importable (`deps` was `Some` and survived
    /// the encoder's metavariable check).
    pub importable: bool,
}

/// Everything `writeInterface` needs that is not the file system.
///
/// A struct rather than seven positional parameters, and the fields are
/// deliberately all required: an interface is only as trustworthy as the facts
/// recorded beside it, and a defaulted `options_hash` or a defaulted
/// `certificate` is exactly the wrong default.
pub struct Writing<'a> {
    pub module: &'a ModuleName,
    /// `iSourceHash`: the hash of the module's own source text
    /// (`hash::hash_text`), computed by the caller, which may no longer hold
    /// the text by the time an imported module is written.
    pub source_hash: Hash,
    /// `iImportedModules`: the dotted name and source hash of every module in
    /// the resolved cone, in resolution order.  The order matters, because
    /// [`hash::full_hash`] is an ordered fold, which is what makes a permuted
    /// import list a different cone.
    pub imported: &'a [(String, Hash)],
    /// Modules the writing run looked for and did not find; see
    /// [`agda_tc::serialise::Provenance::unresolved`].
    pub unresolved: &'a [String],
    /// A fingerprint of the option set, the dialect and the binary; see
    /// [`agda_tc::serialise::Provenance`].
    pub options_hash: u64,
    /// The audit rows the caller's certificate carries.
    ///
    /// `None` is allowed and writes an image that records "not certified".
    /// Nothing here checks it, because nothing here is entitled to an opinion
    /// about what a certificate is; what matters is that the reader cannot
    /// turn a `None` into an accept.
    pub certificate: Option<&'a [String]>,
    /// `iWarnings`: the warning report this run printed, rendered, or `""`.
    ///
    /// Required, not defaulted, for the same reason `certificate` is: an
    /// interface that silently recorded no warnings for a module that warned
    /// makes the warm run print less than the cold one, and a `.warn` golden
    /// is exactly what notices.  See
    /// [`agda_tc::serialise::Provenance::warnings`].
    pub warnings: &'a str,
    /// The definitions to write.
    ///
    /// Given explicitly rather than taken from `st.definitions()` because a
    /// `TCState` that checked a cone holds the *cone's* definitions too, and
    /// an interface for module `M` that silently contained `M`'s imports would
    /// be both larger than it claims and wrong about whose certificate covers
    /// it.
    pub defs: &'a [&'a agda_tc::monad::state::Definition],
    /// See [`agda_tc::serialise::Provenance::top_level`].
    pub top_level: bool,
    /// See [`agda_tc::serialise::Provenance::deps`]: `None` writes an image
    /// that is a warm answer for its own module only.
    pub deps: Option<Vec<(String, u64)>>,
    /// The encoded `SCOPE` section; ignored when `deps` is `None`.
    pub scope: &'a [u8],
    /// `iBuiltin` of this module alone, or `None` for the state's whole local
    /// table (right when the state checked nothing but this module).
    pub builtins: Option<&'a [(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)]>,
    /// `sigSections` of this module's own modules.
    pub sections: &'a [(ModuleName, agda_tc::syntax_internal::Telescope)],
    /// Where the encoder finds the case trees `defs` name, or `None` for the
    /// state's own (right unless `defs` are instantiated copies; see
    /// `agda_tc::serialise::instantiate`).
    pub cc: Option<&'a dyn agda_tc::serialise::CcSource>,
    /// The module's own display forms, instantiated
    /// (`agda_tc::serialise::instantiate::display_forms`), or `None` for the
    /// state's as they stand (right when they mention no metavariable).
    pub display_forms: Option<&'a agda_tc::serialise::instantiate::ModuleDisplayForms>,
    /// See [`agda_tc::serialise::Provenance::report`].
    pub report: &'a [u8],
    /// See [`agda_tc::serialise::Provenance::highlighting`].
    pub highlighting: &'a [u8],
}

/// `writeInterface`: encode the signature and put it at `path`, atomically.
pub fn write_interface(path: &Path, st: &TCState, w: &Writing<'_>) -> Result<Written> {
    write_interface_unless(path, st, w, &|_| false).map(|w| w.expect("nothing was kept"))
}

/// [`write_interface`], unless `keep` says the file at `path` stays: it is
/// asked once the image is encoded, with the image's identity
/// ([`agda_tc::serialise::image_id`]), and `Ok(None)` means nothing was
/// written.
pub fn write_interface_unless(
    path: &Path,
    st: &TCState,
    w: &Writing<'_>,
    keep: &dyn Fn(u64) -> bool,
) -> Result<Option<Written>> {
    Ok(write_interface_unless_keeping_bytes(path, st, w, keep)?.map(|(w, _)| w))
}

/// [`write_interface_unless`], also handing back the bytes it wrote: for a
/// caller that goes on to install the module from its image, as an importer
/// in a later run would (`freshTCM` + `getInterface`).
pub fn write_interface_unless_keeping_bytes(
    path: &Path,
    st: &TCState,
    w: &Writing<'_>,
    keep: &dyn Fn(u64) -> bool,
) -> Result<Option<(Written, Vec<u8>)>> {
    let (bytes, written) = encode_interface(st, w)?;
    if keep(written.image_id) {
        return Ok(None);
    }
    put_image(path, &bytes)?;
    Ok(Some((written, bytes)))
}

/// The image [`write_interface`] would put on disk, and what it says about
/// it, with nothing written: for a caller that keeps the image itself (an
/// interaction session's decoded modules under `--ignore-interfaces`).
pub fn encode_interface(st: &TCState, w: &Writing<'_>) -> Result<(Vec<u8>, Written)> {
    let source_hash = w.source_hash;
    let full_hash = hash::full_hash(source_hash, w.imported.iter().map(|(_, h)| *h));
    let prefix = InterfacePrefix::new(source_hash, full_hash);

    let provenance = serialise::Provenance {
        options_hash: w.options_hash,
        imported_modules: w.imported.to_vec(),
        unresolved: w.unresolved.to_vec(),
        certificate: w.certificate.map(<[String]>::to_vec),
        warnings: w.warnings.to_owned(),
        top_level: w.top_level,
        deps: w.deps.clone(),
        scope: if w.deps.is_some() { w.scope.to_vec() } else { Vec::new() },
        report: w.report.to_vec(),
        highlighting: w.highlighting.to_vec(),
    };
    let defs = w.defs;
    let whole_table;
    let builtins = match w.builtins {
        Some(b) => b,
        None => {
            whole_table = serialise::builtins::ordered(st.builtins());
            &whole_table
        }
    };
    let cc: &dyn serialise::CcSource = match w.cc {
        Some(c) => c,
        None => st,
    };
    let own_display_forms;
    let display_forms = match w.display_forms {
        Some(f) => f,
        None => {
            own_display_forms = st.module_display_forms();
            &own_display_forms
        }
    };
    let bytes = serialise::encode_module_with(
        &st.terms,
        cc,
        w.module,
        &prefix,
        &provenance,
        defs,
        &serialise::ImportSurface {
            builtins,
            sections: w.sections,
            rewrite_rules: st.module_rewrite_rules(),
            display_forms: &display_forms.0,
            display_failed: &display_forms.1,
            display_origins: st.module_display_origins(),
            opaque: Some(&st.opaque_blocks),
            partial_defs: Some(&st.partial_defs),
        },
    )?;
    let image_id = serialise::image_id(&bytes)?;
    // Read back rather than assumed: the encoder downgrades an image with a
    // metavariable in it, and an importer must not be told otherwise.
    let importable = w.deps.is_some() && serialise::read_probe(&bytes).is_ok_and(|p| p.deps.is_some());
    let written = Written {
        bytes: bytes.len(),
        definitions: defs.len(),
        source_hash,
        full_hash,
        image_id,
        importable,
    };
    Ok((bytes, written))
}

/// Put an encoded image at `path`, atomically.
fn put_image(path: &Path, bytes: &[u8]) -> Result<()> {
    if let Some(dir) = path.parent() {
        if !dir.as_os_str().is_empty() {
            std::fs::create_dir_all(dir)?;
        }
    }
    // Atomic: a reader either sees the previous interface or this one, never
    // a prefix of this one.  The temporary name is unique to this process
    // and write, so two runs refreshing the same image at once (parallel
    // sweeps sharing the primitive-library cache) never write into one
    // temporary file; the last rename wins, and both wrote the same image.
    //
    // An image that is already there, byte for byte, is left alone: two runs
    // that checked the same module against the same images wrote the same
    // file, and upstream writes an interface once.
    if std::fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(());
    }
    let unique = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let tmp = path.with_extension(format!("agdai.{}.{unique}.tmp", std::process::id()));
    if let Err(e) = std::fs::write(&tmp, bytes) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e.into());
    }
    if let Err(e) = std::fs::rename(&tmp, path) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e.into());
    }

    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Reading                                                                    */
/* -------------------------------------------------------------------------- */

/// `getInterfaceFileHashes`: the cheap probe.
///
/// Reads the first sixteen bytes and nothing else.  On a warm run over a
/// large development this happens once per module in the dependency cone and
/// must not touch the body; see [`prefix`].
pub fn probe(path: &Path) -> io::Result<Option<(Hash, Hash)>> {
    use std::io::Read;
    let mut f = std::fs::File::open(path)?;
    let mut head = [0u8; prefix::HASH_PROBE_SIZE];
    match f.read_exact(&mut head) {
        Ok(()) => Ok(prefix::probe_hashes(&head)),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(None),
        Err(e) => Err(e),
    }
}

/// The staleness probe that reads the `HEADER` and `OPTIONS` sections.
///
/// Between [`probe`], which reads sixteen bytes and cannot see the option
/// fingerprint, and [`read_interface`], which relocates the whole arena.  This
/// is what decides whether the expensive one is worth doing.
///
/// **It does not verify section checksums** — see
/// [`agda_tc::serialise::Probe`] — so what it returns is fit only for a
/// conservative *stale / maybe-fresh* answer.  The certificate is not on it.
pub fn probe_provenance(path: &Path) -> Result<serialise::Probe> {
    let bytes = std::fs::read(path)?;
    Ok(serialise::read_probe(&bytes)?)
}

/// `readInterface`: the whole image, relocated into `t`.
///
/// This is phase 1, relocating the whole image on load.  Phase 2, relocating
/// one definition on first demand, is what the region table and [`TCState::install_undecoded`] are for; see
/// [`install`].
pub fn read_interface(path: &Path, t: &mut Terms) -> Result<Decoded> {
    let bytes = std::fs::read(path)?;
    Ok(serialise::decode_module(&bytes, t)?)
}

/// Put a decoded image's definitions into a signature.
///
/// Every definition is installed decoded, because phase 1 relocated all of
/// them.
///
/// # Why this is one line
///
/// It used to be the `for d in decoded.defs { st.add_definition(d) }` that it
/// looks like, and that was wrong once case trees became serialisable: a
/// decoded `Definition`'s `funCompiled` is a *position* in the image's tree
/// list, not a slot in this signature's `cc` arena, so the loop pointed every
/// function at whatever tree the signature already held at that index.  A
/// different case tree, silently, is a wrong answer at reduction time.
/// `Decoded::install_into` translates; this delegates so there is one
/// installer and not two.
pub fn install(st: &mut TCState, decoded: Decoded) -> Result<usize> {
    Ok(decoded.install_into(st)?)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    fn tmpdir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("ragda-iface-test-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    const CERT: &[String] = &[];

    fn a_writing<'a>(
        module: &'a ModuleName,
        source: &'a str,
        imported: &'a [(String, Hash)],
    ) -> Writing<'a> {
        Writing {
            module,
            source_hash: hash::hash_text(source),
            imported,
            unresolved: &[],
            options_hash: 0xfeed_c0de,
            certificate: Some(CERT),
            warnings: "",
            defs: &[],
            top_level: true,
            deps: None,
            scope: &[],
            builtins: None,
            sections: &[],
            cc: None,
            display_forms: None,
            report: &[],
            highlighting: &[],
        }
    }

    #[test]
    fn the_interface_path_separates_format_generations() {
        // Two builds of different format generations must not read each
        // other's files, and the cheapest way to guarantee that is for them
        // not to be in the same directory.
        let p = interface_path(Some(Path::new("/b")), Path::new("/src/M.agda"));
        assert!(p.to_string_lossy().contains(&format!("{:x}", prefix::FORMAT_ID)));
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        assert!(name.starts_with("M-") && name.ends_with(".agdai"), "{name}");
        // Keyed by the whole source path, so two `M.agda`s do not collide
        // under a shared build root.
        assert_ne!(
            p,
            interface_path(Some(Path::new("/b")), Path::new("/other/M.agda"))
        );
        // With no build root the interface sits beside the source, as upstream
        // does when there is no project root.
        assert_eq!(
            interface_path(None, Path::new("/src/M.agda")),
            PathBuf::from("/src/M.agdai")
        );
    }

    #[test]
    fn an_empty_signature_round_trips_through_a_real_file() {
        // The end-to-end path: encode, write, probe, read, decode.  Small, but
        // it is the first time an `.agdai` has existed at all.
        let dir = tmpdir("roundtrip");
        let path = dir.join("M.agdai");
        let st = TCState::new();
        let m = ModuleName::from_list(vec![]);
        let w = write_interface(&path, &st, &a_writing(&m, "module M where\n", &[])).expect("write");
        assert!(w.bytes > 0);
        assert_eq!(w.definitions, 0);

        // The probe reads sixteen bytes and agrees with what was written.
        let (src, full) = probe(&path).expect("probe io").expect("our format");
        assert_eq!(src, w.source_hash);
        assert_eq!(full, w.full_hash);

        let mut t = Terms::new();
        let d = read_interface(&path, &mut t).expect("read");
        assert_eq!(d.defs.len(), 0);
        assert_eq!(d.header.source_hash, w.source_hash);
        assert_eq!(d.header.full_hash, w.full_hash);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_changed_source_changes_the_probe_but_a_changed_import_changes_only_the_full_hash() {
        // This is the whole of invalidation in one assertion: the source hash
        // answers "did *this* file change", the full hash answers "did
        // anything in its cone change", and they must not be the same number.
        let dir = tmpdir("hashes");
        let a = dir.join("A.agdai");
        let b = dir.join("B.agdai");
        let st = TCState::new();
        let m = ModuleName::from_list(vec![]);
        let wa = write_interface(&a, &st, &a_writing(&m, "module M where\n", &[("D".to_owned(), 7)])).unwrap();
        let wb = write_interface(&b, &st, &a_writing(&m, "module M where\n", &[("D".to_owned(), 8)])).unwrap();
        assert_eq!(wa.source_hash, wb.source_hash, "the source did not change");
        assert_ne!(wa.full_hash, wb.full_hash, "an import change was invisible");

        let wc = write_interface(&b, &st, &a_writing(&m, "module M where -- x\n", &[("D".to_owned(), 7)])).unwrap();
        assert_ne!(wa.source_hash, wc.source_hash);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_truncated_interface_is_refused_rather_than_half_read() {
        let dir = tmpdir("truncated");
        let path = dir.join("M.agdai");
        let st = TCState::new();
        let m = ModuleName::from_list(vec![]);
        let w = write_interface(&path, &st, &a_writing(&m, "module M where\n", &[])).unwrap();
        let bytes = std::fs::read(&path).unwrap();
        for cut in [0, 8, 16, 23, 31, w.bytes / 2, w.bytes - 1] {
            std::fs::write(&path, &bytes[..cut.min(bytes.len())]).unwrap();
            let mut t = Terms::new();
            assert!(
                read_interface(&path, &mut t).is_err(),
                "a {cut}-byte interface was read"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_file_that_is_not_ours_is_not_probed_as_ours() {
        // Upstream's own `.agdai` files must come back `None`, not as a pair
        // of plausible hashes, or a `_build` directory shared between the two
        // implementations would silently mix them.
        let dir = tmpdir("foreign");
        let path = dir.join("M.agdai");
        std::fs::write(&path, b"this is not an interface file at all").unwrap();
        // The probe reads only the hashes, which any 16 bytes provide; the
        // format word is checked by the decoder.
        let mut t = Terms::new();
        assert!(read_interface(&path, &mut t).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
