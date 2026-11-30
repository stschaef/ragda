//! Round-trip properties for the interface format.
//!
//! These are the correctness argument for the serialiser.  There is no other
//! one: a format is right exactly when what comes back is what went in, and
//! interning makes "what went in" subtler than it looks, because a `QNameId`
//! or a `MetaIdx` is meaningful only relative to its table.  So the properties
//! below are about **identity**, not only structure:
//!
//! * decoding into the arena the image came from returns *the same handles*
//!   ([`the_same_arena_gives_back_the_same_handles`]);
//! * decoding into a fresh arena returns handles that are equal exactly when
//!   the originals were
//!   ([`distinct_names_stay_distinct_in_a_fresh_arena`]);
//! * a name the target arena already holds keeps *its* id
//!   ([`a_name_the_target_already_knows_keeps_its_id`]).
//!
//! And the layout property lazy loading depends on is checked directly, on a
//! module built to have sharing: [`the_layout_supports_per_definition_relocation`].

use super::*;
use crate::monad::state::{
    ConstructorData, DatatypeData, Defn, DisplayForm, EtaEquality, FunctionData, FunctionFlags,
    IsAbstract, IsForced, IsOpaque, Language, MutualId, Polarity, PrimitiveData, RecordData,
};
use crate::syntax_internal::{
    Abs, AbsKind, Blocker, ConHead, Dom, Elim, Level, NamedNameId, NodeTag, Tele, TeleEntry, Term,
    Univ,
};
use agda_syntax::abstract_syntax::name::{ModuleName, Name, QName};
use agda_syntax::common::{
    default_arg_info, default_modality, ConOrigin, DataOrRecord, Hiding, Induction, Modality,
    NameId, OriginIrrelevant, OriginShapeIrrelevant, ProjOrigin, Quantity, QωOrigin, Relevance,
};
use agda_syntax::concrete::name::{Name as CName, NameInScope, NamePart};
use agda_syntax::fixity::Fixity_;
use agda_syntax::literal::Literal;
use agda_syntax::position::Range;
use agda_syntax::top_level_module_name::boot::ModuleNameHash;
use agda_utils::{intern, List1};
use rustc_hash::FxHashSet;

/* -------------------------------------------------------------------------- */
/* Fixture                                                                    */
/* -------------------------------------------------------------------------- */

const P: Tier = Tier::Persistent;

fn cname(s: &str) -> CName {
    CName::Name {
        range: Range::None,
        in_scope: NameInScope::InScope,
        parts: List1::from_vec(vec![NamePart::Id(intern(s))]).unwrap().into(),
    }
}

fn a_name(s: &str, id: u64) -> Name {
    Name::from(agda_syntax::abstract_syntax::name::NameData {
        id: NameId(id, ModuleNameHash(7)),
        concrete: cname(s),
        canonical: cname(s),
        binding_site: Range::None,
        fixity: Fixity_::default(),
        is_record_name: false,
    })
}

fn a_qname(s: &str, id: u64) -> QName {
    QName::new(
        ModuleName::from_list(vec![a_name("M", 1000 + id)]),
        a_name(s, id),
    )
}

fn a_module() -> ModuleName {
    ModuleName::from_list(vec![a_name("M", 1000)])
}

/// A prefix with distinguishable, non-zero hashes, so that a test that loses
/// one notices.
fn a_prefix() -> super::prefix::InterfacePrefix {
    super::prefix::InterfacePrefix::new(0xdead_beef, 0xfeed_face)
}

/// A provenance with a certificate, so that the round-trip tests exercise the
/// arm a real writer uses.  `corrupt::*` builds the uncertified one where it
/// wants it.
fn a_provenance() -> super::Provenance {
    super::Provenance {
        options_hash: 0x0123_4567_89ab_cdef,
        imported_modules: vec![
            ("Agda.Primitive".to_owned(), 0x1111_2222_3333_4444),
            ("Common.Level".to_owned(), 0x5555_6666_7777_8888),
        ],
        unresolved: vec!["Not.On.The.Path".to_owned()],
        certificate: Some(vec![
            "checkSolvedMetas: ran (a test fixture)".to_owned(),
            "Rules.Positivity: vacuous (a test fixture)".to_owned(),
        ]),
        // Non-empty, so that every round-trip and every corruption test in
        // this file exercises the `WARNINGS` section rather than the
        // `push_nonempty` path that omits it.  `a_provenance_without_warnings`
        // is the fixture for the omission.
        warnings: "a.agda:1,1-2: warning: -W[no]TestFixture\nnothing is wrong\n"
            .to_owned(),
        top_level: true,
        deps: None,
        scope: Vec::new(),
        report: Vec::new(),
        highlighting: Vec::new(),
    }
}

/// [`a_provenance`] for a module that warned about nothing, which is 131 of
/// the 142 real ones.
fn a_provenance_without_warnings() -> super::Provenance {
    super::Provenance {
        warnings: String::new(),
        ..a_provenance()
    }
}

struct F {
    t: Terms,
    info: ArgInfoId,
}

fn f() -> F {
    let mut t = Terms::new();
    let info = t.intern_arg_info(default_arg_info());
    F { t, info }
}

impl F {
    fn set(&mut self, n: u32) -> SortId {
        let l = self.t.closed_level(P, n);
        self.t.univ_sort(P, Univ::UType, l)
    }
    /// The type `Set n`.
    fn set_ty(&mut self, n: u32) -> Type {
        let s = self.set(n);
        let s1 = self.set(n + 1);
        let term = self.t.sort_term(P, s);
        Type { sort: s1, term }
    }
    fn q(&mut self, s: &str, id: u64) -> QNameId {
        self.t.intern_qname(a_qname(s, id))
    }
    fn def_term(&mut self, q: QNameId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.t.def(P, q, &es)
    }
}

/// A minimal `Definition`: an axiom of the given type.
fn axiom(t: &mut Terms, name: QNameId, ty: Type) -> Definition {
    Definition {
        name,
        ty: t.promote_ty(ty),
        modality: agda_syntax::common::default_modality(),
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual: MutualId(0),
        compiled_rep: None,
        instance: None,
        instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
        instance_key: None,
        copy: false,
        matchable: FxHashSet::default(),
        no_compilation: false,
        injective: false,
        copattern_lhs: false,
        blocked: Blocker::never(),
        language: Language::WithoutK,
        the_def: Defn::Axiom {
            constr_transp: false,
        },
    }
}

/// The empty builtin table, for the fixtures that bind none.
///
/// Not a `Default::default()` at the call sites: the point of the argument
/// being required is that `encode_module` must not be able to write an image
/// that silently forgot `iBuiltin`, and a named empty table says the fixture
/// meant it.
fn no_builtins() -> crate::monad::builtin::BuiltinThings {
    crate::monad::builtin::BuiltinThings::new()
}

fn encode(t: &Terms, ds: &[&Definition]) -> Vec<u8> {
    super::encode_module(t, &(), &a_module(), &a_prefix(), &a_provenance(), ds, &no_builtins()).expect("encode")
}

/// [`encode`] for the cases that must be refused.
fn encode_err(t: &Terms, ds: &[&Definition]) -> Error {
    super::encode_module(t, &(), &a_module(), &a_prefix(), &a_provenance(), ds, &no_builtins())
        .expect_err("this image must not be written")
}

/* -------------------------------------------------------------------------- */
/* The header and the failure modes                                           */
/* -------------------------------------------------------------------------- */

#[test]
fn an_empty_image_round_trips() {
    let fx = f();
    let bs = encode(&fx.t, &[]);
    let mut t2 = Terms::new();
    let d = decode_module(&bs, &mut t2).expect("decode");
    assert!(d.defs.is_empty());
    assert_eq!(d.module, a_module());
    assert_eq!(d.header.source_hash, 0xdead_beef);
}

#[test]
fn the_header_is_readable_without_relocating_anything() {
    // The warm re-check needs "is this interface current?" to be cheap.  It
    // is the first 32 bytes and no arena is touched.
    let mut fx = f();
    let ty = fx.set_ty(0);
    let q = fx.q("f", 1);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);
    let h = read_header(&bs).unwrap();
    assert_eq!(h.format_version, FORMAT_VERSION);
    assert_eq!(h.shape_hash, SHAPE_HASH);
    assert_eq!(h.source_hash, 0xdead_beef);
}

#[test]
fn a_file_that_is_not_an_image_is_refused() {
    // Long enough to have a prefix, so the format id is what rejects it.
    let junk = b"not an agda interface at all, not even a little bit";
    assert!(read_header(junk).unwrap_err().kind_is_magic());
    // Too short to have one: refused before the format id is even looked at.
    assert!(read_header(&[]).unwrap_err().is_truncated());
    assert!(read_header(&[0u8; 16]).unwrap_err().is_truncated());
    // An upstream `.agdai` is rejected on the format word rather than being
    // half-read; that is the property that lets the two implementations share
    // a `_build` directory.
    let mut upstream = [0u8; 64];
    upstream[16..24].copy_from_slice(&(202_608_290u64).to_le_bytes());
    assert!(read_header(&upstream).unwrap_err().kind_is_magic());
}

#[test]
fn a_version_mismatch_is_refused_rather_than_reinterpreted() {
    let fx = f();
    let mut bs = encode(&fx.t, &[]);
    // The format id lives at offset 16 of the 24-byte prefix, uncompressed,
    // exactly where upstream's `currentInterfaceVersion` does.
    bs[16] = bs[16].wrapping_add(1);
    let mut t2 = Terms::new();
    assert!(
        matches!(
            decode_module(&bs, &mut t2),
            Err(Error::Container(super::base::Error::WrongFormat { .. }))
        ),
        "a bumped format id was not refused"
    );
}

#[test]
fn a_shape_mismatch_is_refused_even_when_the_version_matches() {
    // The belt to the version number's braces: if someone adds a `Defn`
    // constructor and forgets to bump the version, the shape hash still
    // rejects the old image instead of reading it with the codes shifted.
    let fx = f();
    let mut bs = encode(&fx.t, &[]);
    // The shape hash is the first field of the `HEADER` section, and is
    // checked before any section body is read.
    let at = shape_hash_offset(&bs);
    bs[at] ^= 0x01;
    let mut t2 = Terms::new();
    assert!(
        matches!(
            decode_module(&bs, &mut t2),
            Err(Error::ShapeMismatch { .. })
        ),
        "a corrupted shape hash was not refused"
    );
}

#[test]
fn the_two_byte_cursors_encode_the_same_bytes() {
    // The reconciliation left two `Reader`/`Writer` pairs: `bytes`, which the
    // payload encoder is written against, and `base`, which the container is.
    // That is duplicated *code*, and it must not become a duplicated *format*
    // — a container that wrote a length one way and a payload that read it
    // another would be a file that decodes into a wrong term rather than an
    // error.  So: same bytes, and `bytes::Reader` reads what `base::Writer`
    // wrote.
    for v in [
        0u64,
        1,
        127,
        128,
        300,
        16_383,
        16_384,
        u64::from(u32::MAX),
        u64::MAX,
    ] {
        let mut a = bytes::Writer::new();
        a.uvar(v);
        let mut b = super::base::Writer::new();
        b.uvarint(v);
        assert_eq!(a.as_slice(), b.as_slice(), "uvar({v}) differs");

        let bs = b.into_vec();
        let mut r = bytes::Reader::new(&bs, "test");
        assert_eq!(r.uvar(), Ok(v));
        let mut r2 = super::base::Reader::new(&bs);
        assert_eq!(r2.uvarint().unwrap(), v);
    }
    for v in [0i64, -1, 1, -64, 63, i64::MIN, i64::MAX] {
        let mut a = bytes::Writer::new();
        a.ivar(v);
        let mut b = super::base::Writer::new();
        b.ivarint(v);
        assert_eq!(a.as_slice(), b.as_slice(), "ivar({v}) differs");
    }
}

#[test]
fn the_format_id_agrees_with_the_format_version() {
    // Two constants naming the same thing is how a format ends up disagreeing
    // with itself.  `FORMAT_VERSION` is documentation; `FORMAT_ID` is what is
    // on disk; this is the assertion that keeps the first honest.
    assert_eq!(
        super::prefix::FORMAT_ID & 0xffff_ffff,
        u64::from(super::FORMAT_VERSION)
    );
    // And the format id must stay out of the range upstream's date stamps can
    // reach, or the two implementations would misread each other's files.
    assert!(super::prefix::FORMAT_ID > super::prefix::UPSTREAM_VERSION_CEILING);
}

#[test]
fn the_shape_hash_is_covered_by_the_header_section_not_the_prefix() {
    // The prefix is the *probe*: 24 bytes that decide staleness without
    // reading a body.  Putting the shape hash there would make a format change
    // look like a stale interface, which is the same outcome by the wrong
    // route and hides a real incompatibility behind a recheck.
    let fx = f();
    let bs = encode(&fx.t, &[]);
    assert!(
        !bs[..super::prefix::PREFIX_SIZE]
            .windows(8)
            .any(|w| w == super::SHAPE_HASH.to_le_bytes()),
        "the shape hash leaked into the probe"
    );
    let at = shape_hash_offset(&bs);
    assert_eq!(
        &bs[at..at + 8],
        &super::SHAPE_HASH.to_le_bytes(),
        "the shape hash is not the first field of HEADER"
    );
}

/// Where in the file the `HEADER` section's shape hash starts.
fn shape_hash_offset(bs: &[u8]) -> usize {
    let img = super::section::Image::parse(bs).expect("parse");
    let e = img
        .directory()
        .iter()
        .find(|e| e.kind == super::section::SectionKind::HEADER)
        .expect("a HEADER section");
    e.offset as usize
}

#[test]
fn truncation_is_an_error_not_a_short_read() {
    let mut fx = f();
    let ty = fx.set_ty(0);
    let q = fx.q("f", 1);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);
    for cut in [0, 8, 16, 31, 40, bs.len() / 2, bs.len() - 1] {
        let mut t2 = Terms::new();
        let r = decode_module(&bs[..cut.min(bs.len())], &mut t2);
        assert!(r.is_err(), "a {cut}-byte prefix decoded");
    }
}

#[test]
fn a_flipped_bit_is_a_checksum_error_not_a_wrong_term() {
    // The standing rule, mechanised: a mangled definition accepted on the next
    // run is a soundness bug with a long fuse, so every section is checksummed.
    let mut fx = f();
    let ty = fx.set_ty(0);
    let q = fx.q("f", 1);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);

    // Every byte of every section *except* `HEADER`, which is where the
    // checksums themselves live.  Padding between sections is deliberately
    // not covered: it is read by nobody, so a flip there changes nothing.
    let img = super::section::Image::parse(&bs).expect("parse");
    let ranges: Vec<(usize, usize)> = img
        .directory()
        .iter()
        .filter(|e| e.kind != super::section::SectionKind::HEADER)
        .map(|e| (e.offset as usize, (e.offset + e.len) as usize))
        .collect();
    assert!(ranges.len() > 5, "an image with almost no sections");

    let mut flipped = 0;
    for (lo, hi) in ranges {
        for i in lo..hi {
            let mut b = bs.clone();
            b[i] ^= 0x20;
            let mut t2 = Terms::new();
            match decode_module(&b, &mut t2) {
                Err(Error::Checksum { .. }) => flipped += 1,
                Err(e) => panic!("byte {i}: expected a checksum error, got {e}"),
                Ok(_) => panic!("byte {i}: a corrupted image decoded"),
            }
        }
    }
    assert!(flipped > 0);
}

#[test]
fn an_over_long_varint_is_refused() {
    // One value, one encoding: otherwise a content hash over the image is not
    // stable and two byte-different files can mean the same thing.
    let mut r = bytes::Reader::new(&[0x80, 0x00], "test");
    assert_eq!(r.uvar(), Err(Error::BadVarint));
    let mut r = bytes::Reader::new(&[0x7f], "test");
    assert_eq!(r.uvar(), Ok(127));
}

/* -------------------------------------------------------------------------- */
/* Interning identity                                                         */
/* -------------------------------------------------------------------------- */

#[test]
fn the_same_arena_gives_back_the_same_handles() {
    // The strongest form of the round-trip property.  It holds because the
    // decoder rebuilds through the arena's own constructors and the persistent
    // tier is hash-consed all the way down: every node, spine, domain
    // and level summand the image describes is already in the table, so
    // relocating finds it rather than appending a copy.
    let mut fx = f();
    let q = fx.q("f", 1);
    let g = fx.q("g", 2);
    let ty = fx.set_ty(0);
    let arg = fx.def_term(g, &[]);
    let body = fx.def_term(q, &[arg]);
    let s = fx.set(0);
    let d = {
        let mut d = axiom(&mut fx.t, q, ty);
        d.display = Box::new([DisplayForm {
            free_vars: 0,
            pats: Box::new([fx.t.promote(arg)]),
            rhs: fx.t.promote(body),
        }]);
        d
    };
    let bs = encode(&fx.t, &[&d]);
    let before = fx.t.node_counts();
    let out = decode_module(&bs, &mut fx.t).expect("decode");
    assert_eq!(
        fx.t.node_counts(),
        before,
        "relocating into the source arena allocated new nodes"
    );
    let got = &out.defs[0];
    assert_eq!(got.name, q);
    assert_eq!(got.ty.get(), ty);
    assert_eq!(got.display[0].rhs.get(), body);
    assert_eq!(got.display[0].pats[0].get(), arg);
    let _ = s;
}

#[test]
fn distinct_names_stay_distinct_in_a_fresh_arena() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let g = fx.q("g", 2);
    assert_ne!(q, g);
    let ty = fx.set_ty(0);
    let d1 = axiom(&mut fx.t, q, ty);
    let d2 = axiom(&mut fx.t, g, ty);
    let bs = encode(&fx.t, &[&d1, &d2]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    assert_ne!(out.defs[0].name, out.defs[1].name);
    assert_eq!(
        t2.qname(out.defs[0].name).name.id,
        NameId(1, ModuleNameHash(7))
    );
    assert_eq!(
        t2.qname(out.defs[1].name).name.id,
        NameId(2, ModuleNameHash(7))
    );
}

#[test]
fn one_name_used_twice_decodes_to_one_id() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let a = fx.def_term(q, &[]);
    let b = fx.def_term(q, &[a]);
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([fx.t.promote(a)]),
        rhs: fx.t.promote(b),
    }]);
    let bs = encode(&fx.t, &[&d]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let got = &out.defs[0];
    // The name in the definition, the name in the `Def` head of `a` and the
    // one in `b` must all be the same id in the target arena.
    let Term::Def(n1, _) = t2.term(got.display[0].pats[0].get()) else {
        panic!("not a Def")
    };
    let Term::Def(n2, _) = t2.term(got.display[0].rhs.get()) else {
        panic!("not a Def")
    };
    assert_eq!(got.name, n1);
    assert_eq!(n1, n2);
}

#[test]
fn a_name_the_target_already_knows_keeps_its_id() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);

    // A target arena that has interned some *other* names first, so that a
    // naive "append the table" decoder would give `f` another id.  (The ids
    // are process-wide, so `existing` is `q`; the decoder must still not
    // make a second entry.)
    let mut t2 = Terms::new();
    let _junk = t2.intern_qname(a_qname("junk", 90));
    let existing = t2.intern_qname(a_qname("f", 1));
    let _junk2 = t2.intern_qname(a_qname("junk2", 91));
    assert_eq!(existing, q, "ids are process-wide");

    let out = decode_module(&bs, &mut t2).expect("decode");
    assert_eq!(out.defs[0].name, existing);
    assert_eq!(t2.qnames().len(), 3, "the decoder made a second entry for f");
}

#[test]
fn arg_info_identity_survives() {
    // Interning: two eliminations sharing an `ArgInfoId` must still
    // share one after a round trip, and a different `ArgInfo` must still be a
    // different id.
    let mut fx = f();
    let mut hidden = default_arg_info();
    hidden.hiding = Hiding::Hidden;
    let hid = fx.t.intern_arg_info(hidden);
    assert_ne!(hid, fx.info);

    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let x = fx.t.var(P, 0, &[]);
    let es = [
        Elim::Apply(fx.info, x),
        Elim::Apply(hid, x),
        Elim::Apply(fx.info, x),
    ];
    let body = fx.t.def(P, q, &es);
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(body),
    }]);
    let bs = encode(&fx.t, &[&d]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let sp: Vec<Elim> = t2.spine(out.defs[0].display[0].rhs.get()).to_vec();
    assert_eq!(sp.len(), 3);
    let Elim::Apply(i0, _) = sp[0] else { panic!() };
    let Elim::Apply(i1, _) = sp[1] else { panic!() };
    let Elim::Apply(i2, _) = sp[2] else { panic!() };
    assert_eq!(i0, i2, "equal ArgInfos did not share an id");
    assert_ne!(i0, i1, "different ArgInfos merged");
    assert_eq!(t2.arg_info(i1).hiding, Hiding::Hidden);
}

#[test]
fn a_modality_that_is_not_the_default_round_trips() {
    let mut fx = f();
    let mut ai = default_arg_info();
    ai.modality.quantity =
        Quantity::Quantity0(agda_syntax::common::Q0Origin::Q0Erased(Range::None));
    ai.modality.cohesion = agda_syntax::common::Cohesion::Flat;
    ai.hiding = Hiding::Instance(agda_syntax::common::Overlappable::YesOverlap);
    let id = fx.t.intern_arg_info(ai.clone());

    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let x = fx.t.var(P, 0, &[]);
    let body = fx.t.def(P, q, &[Elim::Apply(id, x)]);
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(body),
    }]);
    let bs = encode(&fx.t, &[&d]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let Elim::Apply(got, _) = t2.spine(out.defs[0].display[0].rhs.get())[0] else {
        panic!()
    };
    let back = t2.arg_info(got).clone();
    assert_eq!(back.hiding, ai.hiding);
    assert_eq!(back.modality.quantity, ai.modality.quantity);
    assert_eq!(back.modality.cohesion, ai.modality.cohesion);
    // `Quantityω` must not have been substituted for `Quantity0`.
    assert_ne!(
        back.modality.quantity,
        Quantity::Quantityω(QωOrigin::QωInferred)
    );
}

#[test]
fn symbols_round_trip_by_content_not_by_index() {
    // `Symbol` is an index into a *process-global* interner, so writing the
    // index would be meaningless in another process.  The image carries the
    // text.
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let x = fx.t.var(P, 0, &[]);
    let body = fx.t.lam(
        P,
        fx.info,
        Abs {
            name: intern("some-unusual-binder-name-ξ"),
            kind: AbsKind::Abs,
            body: x,
        },
    );
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(body),
    }]);
    let bs = encode(&fx.t, &[&d]);
    assert!(
        bs.windows(2).any(|w| w == "ξ".as_bytes()),
        "the binder name is not in the image"
    );

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let Term::Lam(_, ab) = t2.term(out.defs[0].display[0].rhs.get()) else {
        panic!()
    };
    assert_eq!(ab.name.as_str(), "some-unusual-binder-name-ξ");
    assert_eq!(ab.kind, AbsKind::Abs);
}

#[test]
fn meta_identity_survives() {
    // A `MetaIdx` is an index into `Terms`'s own table; the image carries the
    // `MetaId` and the decoder re-interns, so two occurrences of one meta stay
    // one meta and two metas stay two.
    let mut fx = f();
    let m1 = agda_syntax::common::MetaId::new(17, ModuleNameHash(7));
    let m2 = agda_syntax::common::MetaId::new(18, ModuleNameHash(7));
    let a = fx.t.meta_v(P, m1, &[]);
    let b = fx.t.meta_v(P, m2, &[]);
    let c = fx.t.meta_v(P, m1, &[]);
    assert_eq!(a, c);

    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([fx.t.promote(a), fx.t.promote(b)]),
        rhs: fx.t.promote(c),
    }]);
    let bs = encode(&fx.t, &[&d]);

    let mut t2 = Terms::new();
    // Intern an unrelated meta first, so a naive index copy would be wrong.
    let _ = t2.intern_meta_id(agda_syntax::common::MetaId::new(99, ModuleNameHash(3)));
    let out = decode_module(&bs, &mut t2).expect("decode");
    let df = &out.defs[0].display[0];
    assert_eq!(df.pats[0].get(), df.rhs.get(), "one meta became two");
    assert_ne!(df.pats[0].get(), df.pats[1].get(), "two metas became one");
    let Term::MetaV(got, _) = t2.term(df.rhs.get()) else {
        panic!()
    };
    assert_eq!(got, m1);
}

/* -------------------------------------------------------------------------- */
/* The internal syntax                                                        */
/* -------------------------------------------------------------------------- */

/// Round-trip a single term through a fresh arena and give back the decoded
/// handle plus the arena it lives in.
fn round_trip_term(fx: &mut F, x: TermId) -> (Terms, TermId) {
    let q = fx.q("root", 999);
    let ty = fx.set_ty(0);
    let mut d = axiom(&mut fx.t, q, ty);
    d.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(x),
    }]);
    let bs = encode(&fx.t, &[&d]);
    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let got = out.defs[0].display[0].rhs.get();
    (t2, got)
}

#[test]
fn every_term_shape_round_trips() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let ch = fx.t.intern_con_head(ConHead {
        name: q,
        data_record: DataOrRecord::IsData,
        inductive: Induction::Inductive,
        fields: Box::new([]),
    });
    let lit = fx.t.intern_literal(Literal::LitNat(42.into()));
    let s = fx.set(0);
    let l = fx.t.closed_level(P, 3);
    let x = fx.t.var(P, 2, &[]);
    let cases: Vec<TermId> = vec![
        fx.t.var(P, 0, &[]),
        fx.t.lam(
            P,
            fx.info,
            Abs {
                name: intern("x"),
                kind: AbsKind::Abs,
                body: x,
            },
        ),
        fx.t.lam(
            P,
            fx.info,
            Abs {
                name: intern("y"),
                kind: AbsKind::NoAbs,
                body: x,
            },
        ),
        fx.t.lit(P, lit),
        fx.t.def(P, q, &[]),
        fx.t.con(P, ch, ConOrigin::ConORecWhere, &[]),
        fx.t.sort_term(P, s),
        fx.t.level_term(P, l),
        fx.t.dont_care(P, x),
        fx.t.dummy(P, intern("a-dummy"), &[]),
    ];
    let brave = fx.t.dummy_brave(P, x, &[]);
    let mut cases = cases;
    cases.push(brave);
    // A `Pi`, which pulls in a `Dom`.
    let dom = fx.t.alloc_dom(
        P,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: true,
            tactic: Some(x),
            sort: Some(s),
            value: x,
        },
    );
    let ty = fx.set_ty(0);
    cases.push(fx.t.pi(
        P,
        dom,
        Abs {
            name: intern("z"),
            kind: AbsKind::Abs,
            body: ty,
        },
    ));

    for (i, c) in cases.iter().enumerate() {
        let (t2, got) = round_trip_term(&mut fx, *c);
        // The shape must survive.  `Term` is not `PartialEq` across arenas —
        // its payloads are handles — so the comparison is on the constructor,
        // with the per-shape payload checks in the tests below.
        assert_eq!(
            std::mem::discriminant(&t2.term(got)),
            std::mem::discriminant(&fx.t.term(*c)),
            "case {i} changed shape"
        );
        // And the spine length, which is the one payload every shape has.
        assert_eq!(
            t2.spine(got).len(),
            fx.t.spine(*c).len(),
            "case {i} changed spine length"
        );
    }
}

#[test]
fn every_sort_shape_round_trips() {
    let mut fx = f();
    let q = fx.q("S", 3);
    let l = fx.t.closed_level(P, 1);
    let s0 = fx.t.univ_sort(P, Univ::UProp, l);
    let s1 = fx.t.univ_sort(P, Univ::USSet, l);
    let x = fx.t.var(P, 0, &[]);
    let dom = fx.t.alloc_dom(
        P,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: None,
            value: x,
        },
    );
    let sorts = vec![
        s0,
        s1,
        fx.t.inf_sort(P, Univ::UType, 4),
        fx.t.nullary_sort(P, NodeTag::SizeUniv),
        fx.t.nullary_sort(P, NodeTag::LockUniv),
        fx.t.nullary_sort(P, NodeTag::LevelUniv),
        fx.t.nullary_sort(P, NodeTag::IntervalUniv),
        fx.t.fun_sort(P, s0, s1),
        fx.t.univ_sort_of(P, s0),
        fx.t.pi_sort(
            P,
            dom,
            s0,
            Abs {
                name: intern("w"),
                kind: AbsKind::Abs,
                body: s1,
            },
        ),
        fx.t.meta_s(
            P,
            agda_syntax::common::MetaId::new(5, ModuleNameHash(7)),
            &[],
        ),
        fx.t.def_s(P, q, &[]),
        fx.t.dummy_s(P, intern("dummy-sort")),
    ];
    for (i, s) in sorts.iter().enumerate() {
        let wrapped = fx.t.sort_term(P, *s);
        let (t2, got) = round_trip_term(&mut fx, wrapped);
        let Term::Sort(gs) = t2.term(got) else {
            panic!("case {i}: not a Sort")
        };
        assert_eq!(
            std::mem::discriminant(&t2.sort(gs)),
            std::mem::discriminant(&fx.t.sort(*s)),
            "sort case {i} changed shape"
        );
    }
    // The `Univ` flag must survive: a `Prop` that came back as a `Set` would
    // be a soundness bug of exactly the long-fuse kind.
    let wrapped = fx.t.sort_term(P, s0);
    let (t2, got) = round_trip_term(&mut fx, wrapped);
    let Term::Sort(gs) = t2.term(got) else {
        panic!()
    };
    assert_eq!(t2.sort(gs).univ(), Some(Univ::UProp));
}

#[test]
fn levels_round_trip_with_their_summands() {
    let mut fx = f();
    let a = fx.t.var(P, 0, &[]);
    let b = fx.t.var(P, 1, &[]);
    let l = fx.t.max_level(
        P,
        5,
        &[
            crate::syntax_internal::PlusLevel { n: 1, atom: a },
            crate::syntax_internal::PlusLevel { n: 2, atom: b },
        ],
    );
    let term = fx.t.level_term(P, l);
    let (t2, got) = round_trip_term(&mut fx, term);
    let Term::Level(gl) = t2.term(got) else {
        panic!()
    };
    let lv: Level = t2.level(gl);
    assert_eq!(lv.constant, 5);
    let ps = t2.level_plus(gl).to_vec();
    assert_eq!(ps.len(), 2);
    // Upstream's `Ord Term` sorts de Bruijn indices *down* (#2765), so `@1+2`
    // comes before `@0+1` (`syntax_internal::ord`).
    assert_eq!(ps[0].n, 2);
    assert_eq!(ps[1].n, 1);
    assert_ne!(ps[0].atom, ps[1].atom);
}

#[test]
fn all_three_elimination_shapes_round_trip() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let p = fx.q("fst", 2);
    let x = fx.t.var(P, 0, &[]);
    let y = fx.t.var(P, 1, &[]);
    let z = fx.t.var(P, 2, &[]);
    let es = [
        Elim::Apply(fx.info, x),
        Elim::Proj(ProjOrigin::ProjPostfix, p),
        Elim::IApply(x, y, z),
    ];
    let term = fx.t.def(P, q, &es);
    let (t2, got) = round_trip_term(&mut fx, term);
    let sp = t2.spine(got).to_vec();
    assert_eq!(sp.len(), 3);
    assert!(matches!(sp[0], Elim::Apply(..)));
    match sp[1] {
        Elim::Proj(o, n) => {
            assert_eq!(o, ProjOrigin::ProjPostfix);
            assert_eq!(t2.qname(n).name.id, NameId(2, ModuleNameHash(7)));
        }
        _ => panic!("not a Proj"),
    }
    match sp[2] {
        Elim::IApply(a, b, c) => {
            assert_ne!(a, b);
            assert_ne!(b, c);
        }
        _ => panic!("not an IApply"),
    }
}

#[test]
fn every_dom_field_round_trips() {
    let mut fx = f();
    let x = fx.t.var(P, 0, &[]);
    let s = fx.set(0);
    let tac = fx.t.var(P, 1, &[]);
    let dom = fx.t.alloc_dom(
        P,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: true,
            tactic: Some(tac),
            sort: Some(s),
            value: x,
        },
    );
    let ty = fx.set_ty(0);
    let term = fx.t.pi(
        P,
        dom,
        Abs {
            name: intern("q"),
            kind: AbsKind::NoAbs,
            body: ty,
        },
    );
    let (t2, got) = round_trip_term(&mut fx, term);
    let Term::Pi(gd, ab) = t2.term(got) else {
        panic!()
    };
    let d = *t2.dom(gd);
    assert!(d.is_finite);
    assert!(d.tactic.is_some());
    assert!(d.sort.is_some());
    assert_eq!(ab.kind, AbsKind::NoAbs);
    assert_eq!(ab.name.as_str(), "q");
}

/// A named domain keeps its *own* name, not the `Abs` name, and the first
/// name of the module's `ARENA_NAMED_NAMES` table (index 0, which collides
/// with `SENTINEL` unless the on-disk field is shifted) is not read back as
/// "unnamed".  `f : {x = y : Nat} {z = w : Nat} → Set`.  d34e533c wrote the
/// index unshifted: the first name came back NONE, and `dom_label` fell back
/// to `y`, so an importer accepted `f {y = 3}`.
#[test]
fn a_named_domain_keeps_its_name_not_the_binder() {
    use agda_syntax::common::{NamedName, Origin, Ranged, WithOrigin};
    use crate::syntax_internal::Type;
    let mut fx = f();
    let nn = |s: &str| -> NamedName {
        WithOrigin {
            origin: Origin::UserWritten,
            thing: Ranged {
                range: Range::None,
                thing: intern(s),
            },
        }
    };
    let x_name = fx.t.intern_named_name(Some(nn("x")));
    let z_name = fx.t.intern_named_name(Some(nn("z")));
    let set = fx.set_ty(0);
    let mk = |fx: &mut F, name| {
        fx.t.alloc_dom(
            P,
            Dom {
                info: fx.info,
                name,
                is_finite: false,
                tactic: None,
                sort: None,
                value: set.term,
            },
        )
    };
    let dz = mk(&mut fx, z_name);
    let inner = fx.t.pi(
        P,
        dz,
        Abs {
            name: intern("w"),
            kind: AbsKind::Abs,
            body: set,
        },
    );
    let inner_ty = Type {
        sort: set.sort,
        term: inner,
    };
    let dx = mk(&mut fx, x_name);
    let term = fx.t.pi(
        P,
        dx,
        Abs {
            name: intern("y"),
            kind: AbsKind::Abs,
            body: inner_ty,
        },
    );
    let (t2, got) = round_trip_term(&mut fx, term);
    let Term::Pi(gx, ab) = t2.term(got) else {
        panic!()
    };
    let name_of = |d| t2.named_name(t2.dom(d).name).map(|n| n.thing.thing.as_str().to_owned());
    assert_eq!(name_of(gx).as_deref(), Some("x"));
    assert_eq!(ab.name.as_str(), "y");
    let Term::Pi(gz, ab2) = t2.term(ab.body.term) else {
        panic!()
    };
    assert_eq!(name_of(gz).as_deref(), Some("z"));
    assert_eq!(ab2.name.as_str(), "w");
}

#[test]
fn every_literal_shape_round_trips() {
    let mut fx = f();
    let qn = a_qname("quoted", 77);
    let lits = [
        Literal::LitNat(num_bigint::BigInt::from(-123_456_789_012_345i64)),
        Literal::LitNat(0.into()),
        Literal::LitWord64(u64::MAX),
        Literal::LitFloat(-0.5),
        Literal::LitString("hello, κόσμε".into()),
        // A lone surrogate: the port keeps `LitChar` as a raw scalar value
        // precisely so this does not become a decode error.
        Literal::LitChar(0xD800),
        Literal::LitQName(Box::new(qn.clone())),
    ];
    for (i, l) in lits.iter().enumerate() {
        let id = fx.t.intern_literal(l.clone());
        let term = fx.t.lit(P, id);
        let (t2, got) = round_trip_term(&mut fx, term);
        let Term::Lit(gid) = t2.term(got) else {
            panic!("case {i}: not a Lit")
        };
        assert_eq!(&*t2.literal(gid), l, "literal case {i}");
    }
}

#[test]
fn a_deep_term_round_trips_without_the_rust_stack() {
    // Both the encoder's post-order walk and the decoder's relocation are
    // iterative; a deep recursion is forbidden here, and a stack
    // overflow is a SIGSEGV rather than an error message.
    const DEPTH: u32 = 20_000;
    let mut fx = f();
    let mut x = fx.t.var(P, 0, &[]);
    for _ in 0..DEPTH {
        x = fx.t.lam(
            P,
            fx.info,
            Abs {
                name: intern("x"),
                kind: AbsKind::Abs,
                body: x,
            },
        );
    }
    let (t2, got) = round_trip_term(&mut fx, x);
    let mut n = 0u32;
    let mut cur = got;
    while let Term::Lam(_, ab) = t2.term(cur) {
        n += 1;
        cur = ab.body;
    }
    assert_eq!(n, DEPTH);
}

/* -------------------------------------------------------------------------- */
/* The layout                                                                 */
/* -------------------------------------------------------------------------- */

/// Two definitions that share a subterm, which is the case
/// per-definition relocation has to cope with.
fn sharing_module() -> (F, Vec<Definition>) {
    let mut fx = f();
    let shared_q = fx.q("shared", 1);
    let f1 = fx.q("f", 2);
    let f2 = fx.q("g", 3);
    let ty = fx.set_ty(0);
    let shared = fx.def_term(shared_q, &[]);
    let a = fx.def_term(f1, &[shared]);
    let b = fx.def_term(f2, &[shared]);
    let mut d1 = axiom(&mut fx.t, f1, ty);
    d1.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(a),
    }]);
    let mut d2 = axiom(&mut fx.t, f2, ty);
    d2.display = Box::new([DisplayForm {
        free_vars: 0,
        pats: Box::new([]),
        rhs: fx.t.promote(b),
    }]);
    (fx, vec![d1, d2])
}

#[test]
fn a_node_two_definitions_reach_lands_in_the_shared_region() {
    let (fx, ds) = sharing_module();
    let roots: Vec<Vec<graph::Ref>> = ds.iter().map(|d| defs::roots(d, &(), &fx.t).unwrap()).collect();
    let g = graph::Graph::build(&fx.t, &roots, &[]).unwrap();
    assert!(
        g.shared.node_len > 0,
        "nothing was shared, so this test proves nothing"
    );
    assert_eq!(g.regions.len(), 2);
    // Each definition's own `Def f [shared]` node is private to it.
    assert!(g.regions[0].node_len > 0);
    assert!(g.regions[1].node_len > 0);
}

#[test]
fn the_layout_supports_per_definition_relocation() {
    // This is the property lazy loading rests on, and the reason the layout
    // is two-tier rather than one range per definition: relocating definition
    // `k` must need only the shared region and `k`'s own range.
    let (fx, ds) = sharing_module();
    let roots: Vec<Vec<graph::Ref>> = ds.iter().map(|d| defs::roots(d, &(), &fx.t).unwrap()).collect();
    let g = graph::Graph::build(&fx.t, &roots, &[]).unwrap();
    g.check_layout().expect("layout invariant");

    // Spelled out again here rather than trusting `check_layout`, because
    // `check_layout` is the thing under test.
    let shared_end = g.shared.node_end();
    for (k, reg) in g.regions.iter().enumerate() {
        for ix in reg.node_start..reg.node_end() {
            let n = g.nodes[ix as usize];
            for (kind, w) in graph::node_shape(n.tag, n.flags)
                .unwrap()
                .iter()
                .zip([n.a, n.b, n.c, n.d])
            {
                if *kind == graph::Word::NodeRef {
                    assert!(w < ix, "def {k}: node {ix} references {w}, ahead of it");
                    assert!(
                        w < shared_end || (w >= reg.node_start && w < reg.node_end()),
                        "def {k}: node {ix} references {w} in another definition's range"
                    );
                }
            }
        }
    }
}

#[test]
fn the_regions_tile_the_image_without_gaps_or_overlap() {
    let (fx, ds) = sharing_module();
    let roots: Vec<Vec<graph::Ref>> = ds.iter().map(|d| defs::roots(d, &(), &fx.t).unwrap()).collect();
    let g = graph::Graph::build(&fx.t, &roots, &[]).unwrap();
    // Index 0 is the reserved sentinel, so the shared region starts at 1.
    let mut at = 1u32;
    for r in std::iter::once(&g.shared).chain(g.regions.iter()) {
        assert_eq!(r.node_start, at, "regions are not contiguous");
        at += r.node_len;
    }
    assert_eq!(at as usize, g.nodes.len());
    assert_eq!(g.shared.node_start, 1, "the sentinel was not reserved");
}

#[test]
fn the_definition_index_addresses_each_payload_separately() {
    // Lazy loading needs the payloads addressable one at a time, not as one
    // blob to be read front to back.
    let (fx, ds) = sharing_module();
    let refs: Vec<&Definition> = ds.iter().collect();
    let bs = encode(&fx.t, &refs);
    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).unwrap();
    assert_eq!(out.defs.len(), 2);
    assert_eq!(out.regions.len(), 2);
    let slots = out.undecoded_slots(crate::monad::base::ModuleId(0));
    assert_eq!(slots.len(), 2);
    for (s, r) in slots.iter().zip(out.regions.iter()) {
        match s {
            crate::monad::state::DefSlot::Undecoded { range, .. } => {
                assert_eq!(range.start, r.node_start);
                assert_eq!(range.len, r.node_len);
            }
            crate::monad::state::DefSlot::Decoded(_) => panic!("not undecoded"),
        }
    }
}

#[test]
fn encoding_is_deterministic() {
    // Two encodings of the same module must be byte-equal, or content hashing
    // an interface is meaningless and a rebuild always looks dirty.  The risk
    // is real: the shared region's roots come out of a `HashMap`.
    let (fx, ds) = sharing_module();
    let refs: Vec<&Definition> = ds.iter().collect();
    let a = encode(&fx.t, &refs);
    let b = encode(&fx.t, &refs);
    assert_eq!(a, b);
}

/* -------------------------------------------------------------------------- */
/* Definitions                                                                */
/* -------------------------------------------------------------------------- */

#[test]
fn every_defn_shape_round_trips() {
    let mut fx = f();
    let q = fx.q("d", 1);
    let other = fx.q("c", 2);
    let ty = fx.set_ty(0);
    let ch = fx.t.intern_con_head(ConHead {
        name: other,
        data_record: DataOrRecord::IsRecord(
            agda_syntax::common::PatternOrCopattern::CopatternMatching,
        ),
        inductive: Induction::CoInductive,
        fields: Box::new([agda_syntax::common::Arg::new(default_arg_info(), other)]),
    });
    let x = fx.t.var(P, 0, &[]);
    let dom = fx.t.alloc_dom(
        P,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: None,
            value: x,
        },
    );
    let tel = Tele {
        entries: vec![TeleEntry {
            name: intern("a"),
            dom,
        }],
    };
    let cases: Vec<Defn> = vec![
        Defn::Axiom {
            constr_transp: true,
        },
        Defn::DataOrRecSig { n_pars: 3 },
        Defn::GeneralizableVar { n_gen: 2 },
        Defn::AbstractDefn(Box::new(Defn::DataOrRecSig { n_pars: 1 })),
        Defn::Function(Box::new(FunctionData {
            clauses: Box::new([]),
            compiled: None,
            split_tree: None,
            treeless: None,
            mutual: Some(Box::new([other])),
            terminates: Some(true),
            abstr: IsAbstract::AbstractDef,
            projection: Some(Box::new(crate::monad::state::Projection {
                orig: Some(other),
                from_type: q,
                index: 2,
                like_orig: None,
            })),
            flags: FunctionFlags(FunctionFlags::INLINE | FunctionFlags::MACRO),
            ext_lam: Some((1, 2)),
            with: Some(other),
            is_kan_op: None,
            inv: Default::default(),
            opaque: IsOpaque::OpaqueDef(9),
        })),
        Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                    universe_check_off: false,
            n_pars: 1,
            n_ixs: 2,
            clause: None,
            cons: Box::new([other]),
            sort: fx.t.promote_ty(ty),
            mutual: None,
            abstr: IsAbstract::ConcreteDef,
            path_cons: Box::new([other]),
            transp: Some(other),
            transp_ix: Some(q),
        })),
        Defn::Record(Box::new(RecordData {
positivity_checked: true,
                    universe_check_off: false,
                    termination_off: false,
            clause: None,
            con_head: ch,
            named_con: true,
            fields: Box::new([agda_syntax::common::Arg::new(default_arg_info(), other)]),
            tel: tel.clone(),
            mutual: Some(Box::new([])),
            eta_equality: EtaEquality::Specified(true),
            pattern_matching: true,
            induction: Some(Induction::CoInductive),
            terminates: Some(false),
            abstr: IsAbstract::AbstractDef,
            comp: Some(other),
        })),
        Defn::Constructor(Box::new(ConstructorData {
inline: false,
            n_pars: 2,
            arity: 3,
            src_con: ch,
            data_name: q,
            abstr: IsAbstract::ConcreteDef,
            inductive: Induction::Inductive,
            comp: Some(crate::monad::state::CompKit { transp: Some(q), hcomp: Some(other) }),
            proj: Some(Box::new([other])),
            forced: Box::new([IsForced::Forced, IsForced::NotForced]),
            erased: Some(Box::new([true, false])),
            erasure: true,
        })),
        Defn::Primitive(Box::new(PrimitiveData {
            abstr: IsAbstract::ConcreteDef,
            name: intern("primIMax"),
            clauses: Box::new([]),
            inv: Default::default(),
            compiled: None,
            opaque: IsOpaque::TransparentDef,
            // `true` rather than the default, deliberately: a decoder that
            // hardcoded `covered: false` -- or dropped the byte -- would round
            // trip a `false` here and this case would still pass. The
            // *dangerous* direction is a decoder that hardcodes `true`, which
            // the shape hash covers (`primitive=covered` in `SHAPE_STRING`),
            // and the cheap direction is this.
            covered: true,
            // `true` for the same reason, and independently of `covered`: two
            // adjacent bools are exactly the pair a decoder can read in the
            // wrong order or collapse into one, and only differing values
            // would catch that -- so the *other* half of this test is the
            // `covered: false, terminates: true` case below.
            terminates: true,
        })),
        Defn::Primitive(Box::new(PrimitiveData {
            abstr: IsAbstract::ConcreteDef,
            name: intern("primIMin"),
            clauses: Box::new([]),
            inv: Default::default(),
            compiled: None,
            opaque: IsOpaque::TransparentDef,
            // The two flags disagree, so a decoder that read one byte twice,
            // or swapped the two, round trips wrong here and the case fails.
            covered: false,
            terminates: true,
        })),
    ];

    for (i, dn) in cases.into_iter().enumerate() {
        let mut d = axiom(&mut fx.t, q, ty);
        d.the_def = dn;
        d.polarity = Box::new([Polarity::Contravariant, Polarity::Nonvariant]);
        d.arg_occurrences = vec![
            crate::positivity::occurrence::Occurrence::GuardPos,
            crate::positivity::occurrence::Occurrence::Unused,
        ];
        d.generalized_params = Box::new([None, Some(intern("gp"))]);
        d.mutual = MutualId(4);
        d.compiled_rep = Some(Box::new(crate::monad::state::CompiledRepresentation {
            ghc: Some("ghc-code".into()),
            js: None,
        }));
        d.instance = Some(other);
        d.copy = true;
        d.matchable = [q, other].into_iter().collect();
        d.no_compilation = true;
        d.injective = true;
        d.copattern_lhs = true;
        d.language = Language::Cubical(true);

        // A run with ten opaque blocks, so the function's `OpaqueDef 9` names
        // a block that has an `OpaqueId`; the image carries the id, and the
        // definition a position in the image's table (installing maps it).
        let mut opq = crate::opacity::OpaqueTables::default();
        let oid = |n: u64| {
            agda_syntax::common::OpaqueId(n, agda_syntax::top_level_module_name::ModuleNameHash(77))
        };
        for n in 0..10 {
            opq.push_block(oid(n), Default::default());
        }
        // `iPartialDefs`: the run lists this module's definition and another
        // module's; the image carries its own only.
        let partial: rustc_hash::FxHashMap<QNameId, bool> =
            [(q, false), (other, false)].into_iter().collect();
        let bs = super::encode_module_with(
            &fx.t,
            &(),
            &a_module(),
            &a_prefix(),
            &a_provenance(),
            &[&d],
            &super::ImportSurface {
                builtins: &[],
                sections: &[],
                rewrite_rules: &[],
                display_forms: &[],
                display_failed: &[],
                display_origins: &[],
                opaque: Some(&opq),
                partial_defs: Some(&partial),
            },
        )
        .expect("encode");
        let mut t2 = Terms::new();
        let out = decode_module(&bs, &mut t2)
            .unwrap_or_else(|e| panic!("defn case {i} did not decode: {e}"));
        let got = &out.defs[0];
        assert_eq!(out.partial_defs, vec![got.name], "PARTIAL_DEFS names the module's own partial definition");
        if let (Defn::Function(gf), Defn::Function(_)) = (&got.the_def, &d.the_def) {
            assert_eq!(gf.opaque, IsOpaque::OpaqueDef(0), "defOpaque is an image position");
            assert_eq!(out.opaque.ids, vec![oid(9)], "the image names block 9's OpaqueId");
        }
        assert_eq!(
            std::mem::discriminant(&got.the_def),
            std::mem::discriminant(&d.the_def),
            "defn case {i} changed shape"
        );
        assert_eq!(got.polarity.len(), 2);
        assert_eq!(got.polarity[0], Polarity::Contravariant);
        assert_eq!(got.arg_occurrences.len(), 2);
        assert_eq!(
            got.arg_occurrences[0],
            crate::positivity::occurrence::Occurrence::GuardPos
        );
        assert_eq!(got.generalized_params[0], None);
        assert_eq!(got.generalized_params[1].unwrap().as_str(), "gp");
        // Image-relative (`defs::OpaqueEnc::mutual`): the run's block 4 is
        // the first block this image names.
        assert_eq!(got.mutual, MutualId(0));
        assert_eq!(
            got.compiled_rep.as_ref().unwrap().ghc.as_deref(),
            Some("ghc-code")
        );
        assert!(got.copy && got.no_compilation && got.injective && got.copattern_lhs);
        assert_eq!(got.matchable.len(), 2);
        assert_eq!(got.language, Language::Cubical(true));
    }
}

#[test]
fn a_function_with_a_clause_round_trips() {
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let x = fx.t.var(P, 0, &[]);
    let dom = fx.t.alloc_dom(
        P,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: None,
            value: x,
        },
    );
    let clause = crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele {
            entries: vec![TeleEntry {
                name: intern("n"),
                dom,
            }],
        },
        named_pats: Box::new([]),
        body: Some(x),
        ty: Some(agda_syntax::common::Arg::new(default_arg_info(), ty)),
        catchall: agda_syntax::common::Catchall::YesCatchall(Range::None),
        recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::ExpandedEllipsis {
            range: Range::None,
            with_args: 2,
        },
        where_module: Some(a_module()),
    };
    let mut d = axiom(&mut fx.t, q, ty);
    d.the_def = Defn::Function(Box::new(FunctionData {
        clauses: Box::new([clause]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }));

    let bs = encode(&fx.t, &[&d]);
    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let Defn::Function(gf) = &out.defs[0].the_def else {
        panic!()
    };
    let c = &gf.clauses[0];
    assert_eq!(c.tel.entries.len(), 1);
    assert_eq!(c.tel.entries[0].name.as_str(), "n");
    assert!(c.body.is_some());
    assert!(c.ty.is_some());
    assert!(matches!(
        c.catchall,
        agda_syntax::common::Catchall::YesCatchall(_)
    ));
    assert_eq!(c.unreachable, Some(false));
    assert!(matches!(
        c.ellipsis,
        agda_syntax::common::ExpandedEllipsis::ExpandedEllipsis { with_args: 2, .. }
    ));
    assert_eq!(c.where_module.as_ref(), Some(&a_module()));
}

/* -------------------------------------------------------------------------- */
/* Loud refusals                                                              */
/* -------------------------------------------------------------------------- */

#[test]
fn a_clause_with_patterns_round_trips() {
    // This was a refusal — `Terms` had no `intern_pattern_info`, so a
    // `PatternInfoId` could not be relocated into another arena at all, and
    // writing the clause with an empty pattern list would have changed which
    // clause matched on the next run.  It has one now, and the pattern travels
    // in [`super::trees`]'s pre-order encoding.
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let pat = agda_syntax::common::Arg::new(
        default_arg_info(),
        agda_syntax::common::unnamed(crate::syntax_internal::Pattern::VarP(
            crate::syntax_internal::PatternInfoId(0),
            crate::syntax_internal::DBPatVar {
                name: intern("n"),
                index: 0,
            },
        )),
    );
    let clause = crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele::empty(),
        named_pats: Box::new([pat]),
        body: None,
        ty: None,
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::MaybeRecursive,
        unreachable: None,
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    let mut d = axiom(&mut fx.t, q, ty);
    d.the_def = Defn::Function(Box::new(FunctionData {
        clauses: Box::new([clause]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }));
    let bs = encode(&fx.t, &[&d]);
    // Into a *fresh* arena, which is the harder direction: the `PatternInfoId`
    // has to be rebuilt through `intern_pattern_info` rather than reused.
    let mut t2 = Terms::new();
    let back = decode_module(&bs, &mut t2).expect("decode");
    let Defn::Function(f2) = &back.defs[0].the_def else {
        panic!("not a function")
    };
    let ps = &f2.clauses[0].named_pats;
    assert_eq!(ps.len(), 1, "the pattern list came back empty");
    match &ps[0].thing.thing {
        crate::syntax_internal::Pattern::VarP(i, v) => {
            assert_eq!(v.name, intern("n"));
            assert_eq!(v.index, 0);
            assert_eq!(
                t2.pattern_info(*i),
                fx.t.pattern_info(crate::syntax_internal::PatternInfoId(0))
            );
        }
        other => panic!("the pattern came back as {other:?}"),
    }

    // And into the arena it came from, where the identity property is the
    // strong one: the *same* handle, not an equal record.
    let back = decode_module(&bs, &mut fx.t).expect("decode into the source arena");
    let Defn::Function(f3) = &back.defs[0].the_def else {
        panic!("not a function")
    };
    match &f3.clauses[0].named_pats[0].thing.thing {
        crate::syntax_internal::Pattern::VarP(i, _) => {
            assert_eq!(*i, crate::syntax_internal::PatternInfoId(0));
        }
        other => panic!("the pattern came back as {other:?}"),
    }
}

#[test]
fn a_nested_pattern_round_trips_through_the_iterative_encoder() {
    // A pattern nests as deeply as the user's constructor patterns do, so both
    // directions use an explicit stack.  This is the shape that would come
    // back wrong if the pre-order flattening and the frame stack disagreed
    // about child order: three arguments, the middle one itself a constructor.
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let c_outer = a_con_head(&mut fx, "cons", 2);
    let c_inner = a_con_head(&mut fx, "suc", 3);

    let var = |n: &str, i: u32| {
        agda_syntax::common::Arg::new(
            default_arg_info(),
            agda_syntax::common::unnamed(crate::syntax_internal::Pattern::VarP(
                crate::syntax_internal::PatternInfoId(0),
                crate::syntax_internal::DBPatVar {
                    name: intern(n),
                    index: i,
                },
            )),
        )
    };
    let con = |c, args: Vec<_>| {
        agda_syntax::common::Arg::new(
            default_arg_info(),
            agda_syntax::common::unnamed(crate::syntax_internal::Pattern::ConP(
                c,
                Box::new(crate::syntax_internal::ConPatternInfo {
                    info: crate::syntax_internal::PatternInfoId(0),
                    record: false,
                    fall_through: false,
                    ty: None,
                    lazy: false,
                    prio: 0,
                }),
                args.into_boxed_slice(),
            )),
        )
    };
    let pat = con(
        c_outer,
        vec![
            var("x", 0),
            con(c_inner, vec![var("y", 1), var("z", 2)]),
            var("w", 3),
        ],
    );
    let mut d = axiom(&mut fx.t, q, ty);
    d.the_def = Defn::Function(Box::new(a_function(Box::new([a_clause_with(Box::new([
        pat,
    ]))]))));

    let bs = encode(&fx.t, &[&d]);
    let mut t2 = Terms::new();
    let back = decode_module(&bs, &mut t2).expect("decode");
    let Defn::Function(f2) = &back.defs[0].the_def else {
        panic!("not a function")
    };
    // The order is the whole point: `x`, then the nested constructor, then `w`.
    let names = pattern_var_names(&f2.clauses[0].named_pats);
    assert_eq!(names, vec!["x", "y", "z", "w"], "children came back reordered");
}

/// Every variable name in a pattern list, in pre-order.
fn pattern_var_names(ps: &crate::syntax_internal::NAPs) -> Vec<String> {
    use crate::syntax_internal::Pattern;
    let mut out = Vec::new();
    let mut stack: Vec<&agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>> =
        ps.iter().rev().collect();
    while let Some(p) = stack.pop() {
        match &p.thing.thing {
            Pattern::VarP(_, v) => out.push(v.name.as_str().to_owned()),
            Pattern::ConP(_, _, args) | Pattern::DefP(_, _, args) => {
                stack.extend(args.iter().rev());
            }
            _ => {}
        }
    }
    out
}

fn a_con_head(fx: &mut F, name: &str, id: u64) -> ConHeadId {
    let q = fx.q(name, id);
    let ch = ConHead {
        name: q,
        inductive: Induction::Inductive,
        data_record: DataOrRecord::IsData,
        fields: Box::new([]),
    };
    fx.t.intern_con_head(ch)
}

fn a_clause_with(named_pats: crate::syntax_internal::NAPs) -> crate::syntax_internal::Clause {
    crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele::empty(),
        named_pats,
        body: None,
        ty: None,
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::MaybeRecursive,
        unreachable: None,
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    }
}

fn a_function(clauses: Box<[crate::syntax_internal::Clause]>) -> FunctionData {
    FunctionData {
        clauses,
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: IsAbstract::ConcreteDef,
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }
}

#[test]
fn a_compiled_case_tree_a_source_cannot_produce_is_refused_rather_than_dropped() {
    // Writing `funCompiled` as `None` because the tree could not be found
    // would be a wrong accept manufactured by the encoder: the function would
    // fall back to a clause list the compiler may have already consumed, and
    // it would reduce differently on the next run.  `()` is the `CcSource`
    // with no trees at all, so every `CCId` is a refusal.
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let mut d = axiom(&mut fx.t, q, ty);
    let mut fd = a_function(Box::new([]));
    fd.compiled = Some(crate::monad::state::CCId(0));
    d.the_def = Defn::Function(Box::new(fd));
    assert_eq!(
        super::encode_module(&fx.t, &(), &a_module(), &a_prefix(), &a_provenance(), &[&d], &no_builtins()),
        Err(Error::Unsupported {
            what: "funCompiled"
        })
    );
}

/// A `CcSource` backed by a plain list, so the case-tree tests do not need a
/// whole `TCState`.
struct Trees(Vec<std::rc::Rc<crate::compiled_clause::CompiledClauses>>);

impl super::CcSource for Trees {
    fn cc_tree(
        &self,
        id: crate::monad::state::CCId,
    ) -> Option<std::rc::Rc<crate::compiled_clause::CompiledClauses>> {
        self.0.get(id.0 as usize).cloned()
    }
}

#[test]
fn a_compiled_case_tree_round_trips_with_its_branches_in_order() {
    use crate::compiled_clause::{CCDone, Case, CompiledClauses, WithArity};
    use crate::syntax_internal::ClauseRecursive;

    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let zero = fx.q("zero", 2);
    let suc = fx.q("suc", 3);
    let b0 = fx.def_term(zero, &[]);
    let b1 = fx.def_term(suc, &[b0]);
    let bc = fx.def_term(q, &[]);
    let (p0, p1, pc) = (
        fx.t.promote(b0).get(),
        fx.t.promote(b1).get(),
        fx.t.promote(bc).get(),
    );
    let done = |body| {
        CompiledClauses::Done(CCDone {
            clause_number: 0,
            clause_recursive: ClauseRecursive::NotRecursive,
            bound_vars: Box::new([]),
            body,
        })
    };
    // **All four kinds of branch at once**, because the children of a `Case`
    // are written in one fixed order — constructor branches, then the eta
    // branch, then literal branches, then the catch-all — with no per-child
    // tag, and the decoder rebuilds them by counting.  A test with only
    // constructor branches and a catch-all would not notice a decoder that had
    // the middle two the wrong way round.  Each branch has a *distinct* body,
    // so a swap is visible rather than merely possible.
    let eta_con = a_con_head(&mut fx, "mk", 4);
    let lit_a = fx.t.intern_literal(Literal::LitNat(7.into()));
    let lit_b = fx.t.intern_literal(Literal::LitNat(9.into()));
    let (qe, ql1, ql2) = (fx.q("e", 5), fx.q("l1", 6), fx.q("l2", 7));
    let be = fx.def_term(qe, &[]);
    let bl1 = fx.def_term(ql1, &[]);
    let bl2 = fx.def_term(ql2, &[]);
    let (pe, pl1, pl2) = (
        fx.t.promote(be).get(),
        fx.t.promote(bl1).get(),
        fx.t.promote(bl2).get(),
    );
    let tree = CompiledClauses::Case(
        agda_syntax::common::Arg::new(default_arg_info(), 0),
        Box::new(Case {
            proj_patterns: false,
            con_branches: Box::new([
                (zero, WithArity::new(0, done(p0))),
                (suc, WithArity::new(1, done(p1))),
            ]),
            eta_branch: Some(Box::new((eta_con, WithArity::new(2, done(pe))))),
            lit_branches: Box::new([(lit_a, done(pl1)), (lit_b, done(pl2))]),
            catchall_branch: Some(Box::new(done(pc))),
            fall_through: Some(true),
            lazy_match: false,
        }),
    );
    let trees = Trees(vec![std::rc::Rc::new(tree.clone())]);

    let mut d = axiom(&mut fx.t, q, ty);
    let mut fd = a_function(Box::new([]));
    fd.compiled = Some(crate::monad::state::CCId(0));
    d.the_def = Defn::Function(Box::new(fd));

    let bs = super::encode_module(
        &fx.t,
        &trees,
        &a_module(),
        &a_prefix(),
        &a_provenance(),
        &[&d],
        &no_builtins(),
    )
    .expect("encode");

    // Into the arena it came from: every handle must be the same one, which is
    // what makes `CCDone::body` usable by the evaluator without a fix-up pass.
    let back = decode_module(&bs, &mut fx.t).expect("decode");
    assert_eq!(back.compiled_clauses.len(), 1);
    assert_eq!(back.compiled_clauses[0], tree, "the case tree changed");
    let Defn::Function(f2) = &back.defs[0].the_def else {
        panic!("not a function")
    };
    assert_eq!(
        f2.compiled,
        Some(crate::monad::state::CCId(0)),
        "the image-local CCId is the position in `compiled_clauses`"
    );
}

#[test]
fn case_branches_are_resorted_when_the_reading_session_interns_keys_in_another_order() {
    // The encoder writes `con_branches` in the writing session's `QNameId`
    // order.  A reading session that has already interned the second key
    // gives it the *smaller* id; keeping the written order then leaves the
    // slice unsorted and `Case::con_branch`'s binary search misses a branch
    // that is there (`isHAEquiv.linv (snd (iso→HAEquiv e))` stuck after
    // `Cubical.Foundations.Equiv.HalfAdjoint` came from an interface written
    // in a different import order).
    use crate::compiled_clause::{CCDone, Case, CompiledClauses, WithArity};
    use crate::syntax_internal::ClauseRecursive;

    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    // `QNameId`s are process-wide, so every session of this process orders
    // the keys alike; the image is written in `NameId` order, which here is
    // the reverse (what a session of another run that met the keys in
    // another order would hold).  The `NameId`s are this test's own, so
    // that no other test interns them first.
    let pa = fx.q("pa", 7_104);
    let pb = fx.q("pb", 7_103);
    let pc = fx.q("pc", 7_102);
    assert!(pa < pb && pb < pc);
    let ba = fx.def_term(pa, &[]);
    let bb = fx.def_term(pb, &[]);
    let bc = fx.def_term(pc, &[]);
    let (ba, bb, bc) = (fx.t.promote(ba).get(), fx.t.promote(bb).get(), fx.t.promote(bc).get());
    let done = |body| {
        CompiledClauses::Done(CCDone {
            clause_number: 0,
            clause_recursive: ClauseRecursive::NotRecursive,
            bound_vars: Box::new([]),
            body,
        })
    };
    let tree = CompiledClauses::Case(
        agda_syntax::common::Arg::new(default_arg_info(), 0),
        Box::new(Case {
            proj_patterns: true,
            con_branches: Box::new([
                (pa, WithArity::new(0, done(ba))),
                (pb, WithArity::new(0, done(bb))),
                (pc, WithArity::new(0, done(bc))),
            ]),
            eta_branch: None,
            lit_branches: Box::new([]),
            catchall_branch: None,
            fall_through: None,
            lazy_match: false,
        }),
    );
    let trees = Trees(vec![std::rc::Rc::new(tree)]);
    let mut d = axiom(&mut fx.t, q, ty);
    let mut fd = a_function(Box::new([]));
    fd.compiled = Some(crate::monad::state::CCId(0));
    d.the_def = Defn::Function(Box::new(fd));
    let bs = super::encode_module(
        &fx.t,
        &trees,
        &a_module(),
        &a_prefix(),
        &a_provenance(),
        &[&d],
        &no_builtins(),
    )
    .expect("encode");

    let mut t2 = Terms::new();
    let back = decode_module(&bs, &mut t2).expect("decode");
    let pc2 = t2.intern_qname(a_qname("pc", 7_102));
    let pb2 = t2.intern_qname(a_qname("pb", 7_103));
    let pa2 = t2.intern_qname(a_qname("pa", 7_104));
    assert!(pa2 < pb2 && pb2 < pc2, "the reading order is the reverse of the written one");
    let CompiledClauses::Case(_, bs2) = &back.compiled_clauses[0] else {
        panic!("not a case")
    };
    assert!(
        bs2.con_branches.windows(2).all(|w| w[0].0 < w[1].0),
        "decoded branches must be sorted under the reading session's ids"
    );
    for (key, name) in [(pa2, "pa"), (pb2, "pb"), (pc2, "pc")] {
        let w = bs2.con_branch(key).unwrap_or_else(|| panic!("branch {name} lost"));
        let CompiledClauses::Done(dn) = &w.content else { panic!("not a leaf") };
        let crate::syntax_internal::Term::Def(h, _) = t2.term(dn.body) else {
            panic!("body is not a Def")
        };
        assert_eq!(h, key, "branch {name} has another branch's body");
    }
}

#[test]
fn a_definition_whose_case_tree_is_installed_gets_a_live_cc_id() {
    // `Decoded::defs` carry *image-local* `CCId`s, and installing them without
    // translating would point every function at whatever tree already occupied
    // that slot -- a different case tree, silently.  This is the translation.
    use crate::compiled_clause::{CCDone, CompiledClauses};
    use crate::monad::state::{CCId, TCState};
    use crate::syntax_internal::ClauseRecursive;

    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let body = fx.def_term(q, &[]);
    let tree = CompiledClauses::Done(CCDone {
        clause_number: 7,
        clause_recursive: ClauseRecursive::NotRecursive,
        bound_vars: Box::new([]),
        body: fx.t.promote(body).get(),
    });
    let trees = Trees(vec![std::rc::Rc::new(tree.clone())]);
    let mut d = axiom(&mut fx.t, q, ty);
    let mut fd = a_function(Box::new([]));
    fd.compiled = Some(CCId(0));
    d.the_def = Defn::Function(Box::new(fd));
    let bs = super::encode_module(
        &fx.t,
        &trees,
        &a_module(),
        &a_prefix(),
        &a_provenance(),
        &[&d],
        &no_builtins(),
    )
    .unwrap();

    // A signature that already holds two trees, so image index 0 and live slot
    // 0 are *different* and an untranslated install would be visibly wrong.
    let mut st = TCState::new();
    let decoy = CompiledClauses::Fail(Box::new([]));
    let a = st.add_cc(decoy.clone());
    let b = st.add_cc(decoy);
    assert_eq!((a, b), (CCId(0), CCId(1)));

    let decoded = decode_module(&bs, &mut st.terms).unwrap();
    let n = decoded.install_into(&mut st).expect("install");
    assert_eq!(n, 1);

    let installed = st.definition(crate::monad::state::DefId(0)).expect("installed");
    let Defn::Function(f2) = &installed.the_def else {
        panic!("not a function")
    };
    let id = f2.compiled.expect("the case tree survived");
    assert_ne!(id, CCId(0), "the image-local index was installed verbatim");
    assert_eq!(
        *st.cc_tree(id).expect("a live tree"),
        tree,
        "the definition points at the wrong case tree"
    );
}

#[test]
fn installing_an_instance_restores_the_instance_index() {
    // The soundness-relevant half of `install_into`, and the reason the
    // container's `INSTANCES` section stays unwritten: `Signature::instances`
    // is a *derived* index over `defInstance`, which is already in
    // `DEFINITION_BLOB`.  An install that adds the definition and not the
    // index gives a module a strictly smaller candidate set than the one it
    // was checked with -- an `InstanceNoCandidate` where `agda` succeeds, or a
    // unique candidate where `agda` reports an ambiguity.  Neither is a crash.
    use crate::monad::state::TCState;

    let mut fx = f();
    let class = fx.q("Eq", 1);
    let inst = fx.q("eqNat", 2);
    let ty = fx.set_ty(0);
    let mut d = axiom(&mut fx.t, inst, ty);
    d.instance = Some(class);
    // The overlap mode travels with it: an `INCOHERENT` instance read back
    // as `DefaultOverlap` turns a choice into an ambiguity, and the reverse
    // turns an ambiguity into a choice.
    d.instance_overlap = agda_syntax::common::OverlapMode::Incoherent;
    let bs = encode(&fx.t, &[&d]);

    let mut st = TCState::new();
    let decoded = decode_module(&bs, &mut st.terms).unwrap();
    // The class QName has to be the one *this* state interned, not the one the
    // fixture did: `decode_module` re-interns every QName through
    // `Terms::intern_qname`, and an index that keyed off the writer's handle
    // would look right here and miss at search time.
    let class_here = st.terms.intern_qname(a_qname("Eq", 1));
    assert!(
        st.instances(class_here).is_empty(),
        "the fixture state must start with no instances"
    );
    assert_eq!(decoded.install_into(&mut st).unwrap(), 1);

    let inst_here = st.terms.intern_qname(a_qname("eqNat", 2));
    let found = st.instances(class_here).to_vec();
    assert_eq!(found.len(), 1, "the instance did not reach `_sigInstances`");
    let def = st.definition(found[0]).expect("the indexed definition");
    assert_eq!(def.name, inst_here, "the index points at the wrong definition");
    assert_eq!(def.instance, Some(class_here));
    assert_eq!(def.instance_overlap, agda_syntax::common::OverlapMode::Incoherent);
}

#[test]
fn installing_a_non_instance_adds_nothing_to_the_instance_index() {
    // The other direction: `defInstance = None` must not manufacture a
    // candidate.  An over-full instance table turns a program `agda` accepts
    // into an ambiguity error, which is a wrong reject rather than a wrong
    // accept -- but it is still a divergence, and it is the failure mode a
    // "rebuild the index from the definitions" scheme gets wrong first.
    use crate::monad::state::TCState;

    let mut fx = f();
    let q = fx.q("plain", 3);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    assert_eq!(d.instance, None);
    let bs = encode(&fx.t, &[&d]);

    let mut st = TCState::new();
    let decoded = decode_module(&bs, &mut st.terms).unwrap();
    let qh = st.terms.intern_qname(a_qname("plain", 3));
    assert_eq!(decoded.install_into(&mut st).unwrap(), 1);
    assert!(st.instances(qh).is_empty());
}

#[test]
fn a_scratch_handle_is_refused() {
    // A scratch-id leak with the longest possible fuse: an image written from
    // reduction garbage would be read back as a wrong term on the next run.
    let mut fx = f();
    let s = fx.t.var(Tier::Scratch, 0, &[]);
    assert!(s.is_scratch());
    assert_eq!(
        graph::Ref::Term(s).check_persistent(),
        Err(Error::ScratchHandle {
            raw: s.raw(),
            what: "a reachable subterm"
        })
    );
    let p = fx.t.var(P, 0, &[]);
    assert_eq!(graph::Ref::Term(p).check_persistent(), Ok(()));
}

#[test]
fn a_scratch_handle_in_a_clause_names_the_field_it_came_out_of() {
    // 86 of the 237 `test/Succeed` modules that certify get no interface
    // because of this error, and until now it said only which raw index was
    // bad.  The index identifies nothing: the bug is in whichever pass stored
    // the handle, and the field is the only thing in the message that says
    // which pass that is.
    //
    // A `Clause` is the natural place to demonstrate it, and not by accident:
    // `Definition`'s scalar term fields are `Persistent<_>`, so a scratch
    // handle can only be put in one through `Persistent::assume` -- but
    // `Clause::body` is a bare `Option<TermId>` and `Clause::tel`'s entries
    // hold bare `DomId`s, so a clause is a hole in the `Persistent` discipline
    // that needs no `assume` at all.  That is *why* the serialiser is the only
    // thing in the program that notices, and it is where to look first.
    let mut fx = f();
    let q = fx.q("f", 1);
    let ty = fx.set_ty(0);
    let scratch = fx.t.var(Tier::Scratch, 0, &[]);
    assert!(scratch.is_scratch());

    let clause = crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele { entries: vec![] },
        named_pats: Box::new([]),
        body: Some(scratch),
        ty: None,
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    let mut d = axiom(&mut fx.t, q, ty);
    d.the_def = Defn::Function(Box::new(a_function(Box::new([clause]))));

    let err = encode_err(&fx.t, &[&d]);
    assert_eq!(
        err,
        Error::ScratchHandle {
            raw: scratch.raw(),
            what: "clauseBody"
        },
        "the field the handle came out of is not in the error"
    );
    assert!(
        err.to_string().contains("clauseBody"),
        "the field must reach the -v1 line: {err}"
    );
}

#[test]
fn the_field_a_scratch_handle_is_blamed_on_is_not_a_constant() {
    // The other half: `Watch` advances, so a second field is blamed for a
    // second field's handle.  Without this the label could be a fixed string
    // and the test above would still pass.
    let mut fx = f();
    let q = fx.q("g", 2);
    let ty = fx.set_ty(0);
    let good = fx.t.var(P, 0, &[]);
    let scratch = fx.t.var(Tier::Scratch, 0, &[]);
    let bad_dom = fx.t.alloc_dom(
        Tier::Scratch,
        Dom {
            info: fx.info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: None,
            value: scratch,
        },
    );
    let clause = crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        // The telescope is checked *before* the body, so a sound `Watch` blames
        // `clauseTel` even though the body is fine.
        tel: Tele {
            entries: vec![TeleEntry {
                name: intern("n"),
                dom: bad_dom,
            }],
        },
        named_pats: Box::new([]),
        body: Some(good),
        ty: None,
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    let mut d = axiom(&mut fx.t, q, ty);
    d.the_def = Defn::Function(Box::new(a_function(Box::new([clause]))));

    assert_eq!(
        encode_err(&fx.t, &[&d]),
        Error::ScratchHandle {
            raw: bad_dom.0,
            what: "clauseTel"
        }
    );
}

/// `syntax Σ A (λ x → B) = Σ[ x ∈ A ] B`'s notation, with every part shape
/// and a non-default `ArgInfo` and `NamedName` on a hole, and real ranges
/// everywhere so that the test also shows they are normalised rather than
/// load-bearing.
fn every_notation_part() -> agda_syntax::common::Notation {
    use agda_syntax::common::{
        Arg, BoundVariablePosition, Named, NotationPart, Origin, Ranged, WithOrigin,
    };
    use agda_syntax::position::{Interval, Position, SrcFile};
    let r = Range::interval(
        SrcFile::NONE,
        Interval::new(
            Position {
                pos: 5,
                line: 2,
                col: 3,
            },
            Position {
                pos: 9,
                line: 2,
                col: 7,
            },
        ),
    );
    let rs = |s: &str| Ranged::new(r.clone(), intern(s));
    let mut info = default_arg_info();
    info.hiding = Hiding::Hidden;
    vec![
        NotationPart::IdPart(rs("Σ[")),
        NotationPart::VarPart {
            range: r.clone(),
            position: Ranged::new(r.clone(), BoundVariablePosition::new(1, 0)),
        },
        NotationPart::IdPart(rs("∈")),
        NotationPart::HolePart {
            range: r.clone(),
            hole: Arg {
                info: default_arg_info(),
                thing: Named::new(None, Ranged::new(r.clone(), 0)),
            },
        },
        NotationPart::IdPart(rs("]")),
        NotationPart::HolePart {
            range: r.clone(),
            hole: Arg {
                info,
                thing: Named::new(
                    Some(WithOrigin::new(Origin::Inserted, rs("B"))),
                    Ranged::new(r.clone(), 1),
                ),
            },
        },
        NotationPart::WildPart(Ranged::new(r, BoundVariablePosition::new(1, 1))),
    ]
}

#[test]
fn a_name_with_a_mixfix_notation_round_trips() {
    // `instance EmbPrj Fixity'` (Instances/Common.hs:212) encodes the
    // notation; this used to be refused as `notation=refused`.  Dropping it
    // would make the *next* run parse an importing module differently, so the
    // round trip must give back the same notation part for part.
    let mut fx = f();
    let mut q = a_qname("Σ-syntax", 1);
    q.name.fixity.notation = every_notation_part();
    q.name.fixity.fixity.level =
        agda_syntax::fixity::FixityLevel::Related(agda_syntax::fixity::PrecedenceLevel(-1.5));
    q.name.fixity.fixity.assoc = agda_syntax::fixity::Associativity::RightAssoc;
    let qid = fx.t.intern_qname(q.clone());
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, qid, ty);
    let bs = encode(&fx.t, &[&d]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let back = t2.qname(out.defs[0].name).clone();
    assert_eq!(back.name.fixity.notation, q.name.fixity.notation);
    assert_eq!(back.name.fixity.notation.len(), 7);
    assert_eq!(back.name.fixity.fixity.level, q.name.fixity.fixity.level);
    assert_eq!(back.name.fixity.fixity.assoc, q.name.fixity.fixity.assoc);
    // `Fixity_`'s own `==` (fixity and notation, as upstream's) agrees.
    assert_eq!(back.name.fixity, q.name.fixity);
    // The hole's `ArgInfo` and `NamedName` are part of the notation; `==` on
    // `NotationPart::HolePart` compares the `NamedArg`, but say it directly so
    // that a looser `==` cannot hide a dropped field.
    let agda_syntax::common::NotationPart::HolePart { hole, .. } = &back.name.fixity.notation[5]
    else {
        panic!("part 5 is not a hole: {:?}", back.name.fixity.notation[5])
    };
    assert_eq!(hole.info.hiding, Hiding::Hidden);
    let nm = hole.thing.name.as_ref().expect("the hole's name was dropped");
    assert_eq!(nm.origin, agda_syntax::common::Origin::Inserted);
    assert_eq!(nm.thing.thing.as_str(), "B");
    assert_eq!(hole.thing.thing.thing, 1);
}

#[test]
fn a_notation_is_read_back_from_the_bytes_and_not_defaulted() {
    // Two names differing only in their notation must decode differently:
    // a decoder that filled in `Vec::new()` (the old behaviour) or a fixed
    // notation would pass a test that only round-trips one.
    let mut fx = f();
    let mut q1 = a_qname("_+_", 1);
    q1.name.fixity.notation = vec![agda_syntax::common::NotationPart::IdPart(
        agda_syntax::common::Ranged::new(Range::None, intern("plus")),
    )];
    let q2 = a_qname("_*_", 2);
    let id1 = fx.t.intern_qname(q1.clone());
    let id2 = fx.t.intern_qname(q2.clone());
    let ty1 = fx.set_ty(0);
    let ty2 = fx.set_ty(0);
    let d1 = axiom(&mut fx.t, id1, ty1);
    let d2 = axiom(&mut fx.t, id2, ty2);
    let bs = encode(&fx.t, &[&d1, &d2]);

    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    let n1 = t2.qname(out.defs[0].name).name.fixity.notation.clone();
    let n2 = t2.qname(out.defs[1].name).name.fixity.notation.clone();
    assert_eq!(n1, q1.name.fixity.notation);
    assert!(n2.is_empty(), "an empty notation came back non-empty: {n2:?}");
}

#[test]
fn a_bad_notation_part_tag_is_refused() {
    // The tag byte is validated on decode, like every other tag.
    let mut w = super::bytes::Writer::new();
    w.uvar(1);
    w.u8(4);
    let bytes = w.into_vec();
    let mut r = super::bytes::Reader::new(&bytes, "notation");
    assert_eq!(
        super::tables::dec_notation_for_tests(&mut r),
        Err(Error::BadTag {
            what: "NotationPart",
            tag: 4
        })
    );
}

/* -------------------------------------------------------------------------- */
/* The format's own invariants                                                */
/* -------------------------------------------------------------------------- */

#[test]
fn the_shape_string_is_accurate() {
    // The shape hash is only worth anything if the counts in it are the real
    // ones.  Each of these is a variant count that, if it changed without the
    // string changing, would let an old image be misread.
    let claim = |name: &str, n: usize| {
        let needle = format!("{name}={n};");
        assert!(
            SHAPE_STRING.contains(&needle),
            "SHAPE_STRING is stale: {name} has {n} variants"
        );
    };
    claim("NodeTag", graph::tag::COUNT as usize);
    claim("Defn", 9);
    claim("Term", 11);
    claim("Sort", 12);
    claim("Elim", 3);
    claim("ConOrigin", ConOrigin::ALL.len());
    claim("ProjOrigin", ProjOrigin::ALL.len());
    claim("Occurrence", 6);
    claim("Origin", 9);
}

#[test]
fn the_node_tag_codes_are_a_bijection() {
    let mut seen = std::collections::BTreeSet::new();
    for c in 0..graph::tag::COUNT {
        assert!(seen.insert(c));
        graph::node_shape(c, 0).unwrap_or_else(|_| panic!("tag {c} has no shape"));
    }
    assert!(graph::node_shape(graph::tag::COUNT, 0).is_err());
    assert!(graph::node_shape(255, 0).is_err());
}

#[test]
fn a_dummy_brave_and_a_dummy_named_are_told_apart_by_the_shape() {
    // The only tag whose word kinds depend on the flag bits.  Getting this
    // wrong would read a `Symbol` index as a node index, which is exactly the
    // kind of silent mangling the format is built to prevent.
    assert_eq!(
        graph::node_shape(graph::tag::DUMMY, graph::FLAG_BRAVE).unwrap()[0],
        graph::Word::NodeRef
    );
    assert_eq!(
        graph::node_shape(graph::tag::DUMMY, 0).unwrap()[0],
        graph::Word::TableRef
    );
}

#[test]
fn a_section_named_twice_is_refused() {
    let fx = f();
    let bs = encode(&fx.t, &[]);
    // Overwrite the second directory entry's kind with the first's.  The
    // directory starts at 24 (prefix) + 4 (count) + 4 (flags) and each entry
    // is (kind, encoding, offset, len).
    let mut b = bs.clone();
    let first_kind = u32::from_le_bytes([b[32], b[33], b[34], b[35]]);
    b[48..52].copy_from_slice(&first_kind.to_le_bytes());
    let mut t2 = Terms::new();
    assert!(matches!(
        decode_module(&b, &mut t2),
        Err(Error::BadSectionTable { .. })
            | Err(Error::Checksum { .. })
            | Err(Error::Container(super::base::Error::BadSection { .. }))
    ));
}

/* -------------------------------------------------------------------------- */
/* Small helpers on `Error`, for the tests above                              */
/* -------------------------------------------------------------------------- */

impl Error {
    fn kind_is_magic(&self) -> bool {
        matches!(
            self,
            Error::BadMagic | Error::Container(super::base::Error::WrongFormat { .. })
        )
    }
    fn is_truncated(&self) -> bool {
        matches!(
            self,
            Error::Truncated { .. } | Error::Container(super::base::Error::UnexpectedEof { .. })
        )
    }
}

/* -------------------------------------------------------------------------- */
/* Definition::modality                                                       */
/* -------------------------------------------------------------------------- */

#[test]
fn a_definitions_modality_round_trips_and_is_never_defaulted() {
    // `Definition::modality` is the field whose loss is unsound in the
    // *accepting* direction.  `rules::modality::check_definition_modality`
    // reads it on every use of a definition; a `postulate .a : A` whose
    // irrelevance came back as `default_modality` would make `bad = a`
    // compile on the next run, and the error only ever appears on the cold run
    // that wrote the image.  So: encode it, and check every component
    // individually rather than through one `==`.
    let mut fx = f();
    let ty = fx.set_ty(0);

    let mut cases: Vec<Modality> = Vec::new();
    // Irrelevant, as `postulate .a : A` produces.
    let mut m = default_modality();
    m.relevance = Relevance::Irrelevant(OriginIrrelevant::OIrrDot(Range::None));
    cases.push(m);
    // Shape-irrelevant.
    let mut m = default_modality();
    m.relevance = Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrDotDot(Range::None));
    cases.push(m);
    // Erased, as `@0` produces.
    let mut m = default_modality();
    m.quantity = Quantity::Quantity0(agda_syntax::common::Q0Origin::Q0Erased(Range::None));
    cases.push(m);
    // Linear.
    let mut m = default_modality();
    m.quantity = Quantity::Quantity1(agda_syntax::common::Q1Origin::Q1Linear(Range::None));
    cases.push(m);
    // Cohesion and polarity, which no guard reads yet but which must not be
    // quietly normalised either.
    let mut m = default_modality();
    m.cohesion = agda_syntax::common::Cohesion::Sharp;
    m.polarity = agda_syntax::common::PolarityModality {
        ann: agda_syntax::common::ModalPolarity::StrictlyPositive,
        origin: agda_syntax::common::ModalPolarity::Negative,
        lock: agda_syntax::common::ModalPolarity::UnusedPolarity,
    };
    cases.push(m);
    // Everything at once.
    let mut m = default_modality();
    m.relevance = Relevance::Irrelevant(OriginIrrelevant::OIrrIrrelevant(Range::None));
    m.quantity = Quantity::Quantity0(agda_syntax::common::Q0Origin::Q0(Range::None));
    m.cohesion = agda_syntax::common::Cohesion::Squash;
    cases.push(m);

    for (i, m) in cases.into_iter().enumerate() {
        let q = fx.q("irr", 500 + i as u64);
        let mut d = axiom(&mut fx.t, q, ty);
        d.modality = m.clone();

        let bs = encode(&fx.t, &[&d]);
        let mut t2 = Terms::new();
        let out = decode_module(&bs, &mut t2).expect("decode");
        let got = out.defs[0].modality.clone();

        assert_eq!(
            std::mem::discriminant(&got.relevance),
            std::mem::discriminant(&m.relevance),
            "case {i}: relevance changed constructor"
        );
        assert_eq!(got.relevance, m.relevance, "case {i}: relevance");
        assert_eq!(got.quantity, m.quantity, "case {i}: quantity");
        assert_eq!(got.cohesion, m.cohesion, "case {i}: cohesion");
        // `PolarityModality`'s `PartialEq` looks only at `ann`, exactly as
        // upstream, so the other two components are compared by hand.
        assert_eq!(got.polarity.ann, m.polarity.ann, "case {i}: polarity ann");
        assert_eq!(
            got.polarity.origin, m.polarity.origin,
            "case {i}: polarity origin"
        );
        assert_eq!(
            got.polarity.lock, m.polarity.lock,
            "case {i}: polarity lock"
        );

        // The failure this test exists to catch: a decoder that filled the
        // field in with `default_modality()` would still pass a structural
        // comparison of everything else in the definition.
        let d0 = default_modality();
        let defaulted = got.relevance == d0.relevance
            && got.quantity == d0.quantity
            && got.cohesion == d0.cohesion
            && got.polarity.ann == d0.polarity.ann
            && got.polarity.origin == d0.polarity.origin
            && got.polarity.lock == d0.polarity.lock;
        assert!(!defaulted, "case {i}: the modality was defaulted away");
    }
}

#[test]
fn an_irrelevant_postulate_stays_irrelevant_through_the_image() {
    // The end-to-end version of the field's point, spelled out because the
    // consequence is a soundness bug rather than a wrong pretty-print: the
    // guard in `rules::modality` runs against what comes out of the image.
    let mut fx = f();
    let ty = fx.set_ty(0);
    let q = fx.q("a", 600);
    let mut d = axiom(&mut fx.t, q, ty);
    d.modality.relevance = Relevance::Irrelevant(OriginIrrelevant::OIrrDot(Range::None));

    let bs = encode(&fx.t, &[&d]);
    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    assert!(
        matches!(out.defs[0].modality.relevance, Relevance::Irrelevant(_)),
        "an irrelevant postulate came back relevant; `bad = a` would now compile"
    );
}

/* -------------------------------------------------------------------------- */
/* Field coverage, mechanised                                                 */
/* -------------------------------------------------------------------------- */

/// Every field of `Definition`, destructured exhaustively.
///
/// # Why this exists
///
/// A field added to `Definition` while this module is not looking is the exact
/// failure the standing rule is about: the encoder keeps compiling, the round
/// trip keeps passing, and the new field is silently `Default` on the way back.
/// That is how `modality` — whose loss makes an irrelevant postulate usable —
/// would have escaped.
///
/// Rust has one mechanism that catches it: an exhaustive struct pattern with
/// no `..`.  Adding a field makes **this test fail to compile**, which is a
/// build break rather than a soundness bug with a long fuse.  Anyone who adds
/// a field must come here, decide what the image does with it, and say so.
#[test]
fn every_definition_field_is_accounted_for() {
    let mut fx = f();
    let ty = fx.set_ty(0);
    let q = fx.q("f", 1);
    let d = axiom(&mut fx.t, q, ty);

    let Definition {
        // -- encoded exactly -------------------------------------------------
        name: _,
        ty: _,
        modality: _,
        polarity: _,
        arg_occurrences: _,
        generalized_params: _,
        display: _,
        mutual: _,
        compiled_rep: _,
        instance: _,
        instance_overlap: _,
        instance_key: _,
        copy: _,
        matchable: _,
        no_compilation: _,
        injective: _,
        copattern_lhs: _,
        blocked: _,
        language: _,
        // -- encoded, with refusals inside: a `CCId` or a pattern is an
        //    `Unsupported`/`NoInterner` error rather than a dropped field.
        the_def: _,
    } = d;
}

/// The same guard for `Clause`, whose `named_pats` is the field the format
/// currently refuses rather than encodes.
#[test]
fn every_clause_field_is_accounted_for() {
    let c = crate::syntax_internal::Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele::empty(),
        named_pats: Box::new([]),
        body: None,
        ty: None,
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: crate::syntax_internal::ClauseRecursive::MaybeRecursive,
        unreachable: None,
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };
    let crate::syntax_internal::Clause {
        // Dropped, as upstream drops every `Range` (`instance EmbPrj Range`).
        lhs_range: _,
        full_range: _,
        // Encoded.
        tel: _,
        body: _,
        ty: _,
        catchall: _,
        recursive: _,
        unreachable: _,
        ellipsis: _,
        where_module: _,
        // Refused when non-empty: no `intern_pattern_info` exists.
        named_pats: _,
    } = c;
}

/// And for `Dom`.
#[test]
fn every_dom_field_is_accounted_for() {
    let mut fx = f();
    let x = fx.t.var(P, 0, &[]);
    let d = Dom {
        info: fx.info,
        name: NamedNameId::NONE,
        is_finite: false,
        tactic: None,
        sort: None,
        value: x,
    };
    let Dom {
        info: _,
        is_finite: _,
        tactic: _,
        sort: _,
        value: _,
        // Encoded through `ARENA_NAMED_NAMES` (one-based on disk).
        name: _,
    } = d;
    // The sparse side table hanging off a `DomId` is refused too.
    let id = fx.t.alloc_dom(P, d);
    assert!(fx.t.dom_rew(id).is_none());
}

/* -------------------------------------------------------------------------- */
/* The corruption matrix                                                      */
/* -------------------------------------------------------------------------- */

//  Everything below this line is about one question: what does a decoder do
//  with bytes it did not write?
//
//  The answer has to be "refuse", and it has to be "refuse" for *every*
//  corruption, not for the ones someone thought of.  That is a soundness
//  requirement and not a robustness one, for two separate reasons:
//
//  1. **Memory safety.**  `NodeTag` is a fieldless enum with 24 of 256 valid
//     bit patterns; `TermId`/`SortId`/`LevelId` wrap `NonZeroU32`; `Elim` and
//     `Dom` are `repr(Rust)` and their layout is not stable across
//     compilations.  A `&[Node]` built from a corrupt file and then matched on
//     is undefined behaviour — inside a crate that declares
//     `#![forbid(unsafe_code)]`.  The format's answer is that nothing is ever
//     transmuted: the image holds plain `u32`/`u8`, and every one of them is
//     validated on relocation.  These tests are what says so.
//  2. **A wrong accept.**  A corrupt image that decodes to a *different but
//     well-formed* signature is the worst outcome this subsystem has, because
//     it is silent and it is cached.
//
//  The checksum table catches the accidental cases — bit rot, a half-written
//  file — and the tests that exercise it leave the image otherwise intact.
//  The tests that matter more *reseal* the image after mutating it, so the
//  checksum passes and the corruption reaches the decoder.  That is the
//  adversarial case, and it is the one that has to be safe.

/// Rebuild an image with one or more section bodies mutated, recomputing the
/// header's checksum table so the mutation reaches the decoder.
///
/// Without this every corruption test would be a test of `fnv1a`.  With it,
/// the tag validation, the index bounds checks and the `NonZeroU32` guards are
/// the things under test.
fn reseal(bs: &[u8], mutate: impl Fn(SectionKind, &mut Vec<u8>)) -> Vec<u8> {
    let img = section::Image::parse(bs).expect("the fixture parses");
    let (_, module, _) = read_header_section(&img).expect("the fixture has a header");
    let kinds: Vec<SectionKind> = img
        .directory()
        .iter()
        .map(|e| e.kind)
        .filter(|k| *k != SectionKind::HEADER)
        .collect();

    let mut secs = Sections::default();
    for k in kinds {
        let mut body = img
            .section(k)
            .expect("a section the directory names")
            .expect("present")
            .to_vec();
        mutate(k, &mut body);
        secs.push(k, body);
    }
    let mut w = bytes::Writer::new();
    w.u64(SHAPE_HASH);
    tables::enc_module_name(&mut w, &module).expect("the fixture's module name encodes");
    let sums = std::mem::take(&mut secs.sums);
    w.seq(sums.iter(), |w, (k, s)| {
        w.u32(*k);
        w.u64(*s);
    });
    secs.b.push(SectionKind::HEADER, w.into_vec());
    secs.b
        .finish(&a_prefix())
        .expect("the rebuilt image finishes")
}

/// A small image with sharing, real names, display forms, a provenance record,
/// **a nested pattern and a compiled case tree**: enough sections that "every
/// section" means something, and in particular enough that the mutation sweep
/// below reaches [`super::trees`]'s two iterative decoders.
///
/// Covering those is not optional.  They are the only decoders in the format
/// that maintain an explicit stack and build nodes out of counted children, so
/// they are the only ones where a corrupt count could desynchronise the frame
/// stack from the byte stream.  An image without a case tree in it would have
/// left both of them untested against hostile input.
fn a_corruptible_image() -> Vec<u8> {
    use crate::compiled_clause::{CCDone, Case, CompiledClauses, WithArity};
    use crate::syntax_internal::ClauseRecursive;

    let (mut fx, mut ds) = sharing_module();
    let q = fx.q("h", 10);
    let ty = fx.set_ty(0);
    let zero = fx.q("zero", 11);
    let suc = fx.q("suc", 12);
    let c_suc = a_con_head(&mut fx, "sucC", 13);
    let body = fx.def_term(zero, &[]);
    let body = fx.t.promote(body).get();

    // A `PatternInfo` that is *not* the default one, so that the
    // `ARENA_PATTERN_INFOS` section has real bytes in it and the sweep below
    // can flip them.  `PatternInfoId(0)` is `defaultPatternInfo` in every
    // `Terms`, and an image made only of those has a three-byte table.
    let pi = fx.t.intern_pattern_info(crate::syntax_internal::PatternInfo {
        origin: crate::syntax_internal::PatOrigin::PatOVar(intern("n")),
        as_names: vec![intern("whole"), intern("again")],
    });
    let pi2 = fx.t.intern_pattern_info(crate::syntax_internal::PatternInfo {
        origin: crate::syntax_internal::PatOrigin::PatOSplitArg(intern("arg")),
        as_names: vec![intern("c")],
    });
    let var = |n: &str, i: u32| {
        agda_syntax::common::Arg::new(
            default_arg_info(),
            agda_syntax::common::unnamed(crate::syntax_internal::Pattern::VarP(
                pi,
                crate::syntax_internal::DBPatVar {
                    name: intern(n),
                    index: i,
                },
            )),
        )
    };
    let pat = agda_syntax::common::Arg::new(
        default_arg_info(),
        agda_syntax::common::unnamed(crate::syntax_internal::Pattern::ConP(
            c_suc,
            Box::new(crate::syntax_internal::ConPatternInfo {
                info: pi2,
                record: false,
                fall_through: false,
                ty: None,
                lazy: false,
                prio: 0,
            }),
            Box::new([var("x", 0), var("y", 1)]),
        )),
    );
    let done = CompiledClauses::Done(CCDone {
        clause_number: 0,
        clause_recursive: ClauseRecursive::NotRecursive,
        bound_vars: Box::new([agda_syntax::common::Arg::new(default_arg_info(), intern("x"))]),
        body,
    });
    let tree = CompiledClauses::Case(
        agda_syntax::common::Arg::new(default_arg_info(), 0),
        Box::new(Case {
            proj_patterns: false,
            con_branches: Box::new([
                (zero, WithArity::new(0, done.clone())),
                (suc, WithArity::new(1, done.clone())),
            ]),
            eta_branch: None,
            lit_branches: Box::new([]),
            catchall_branch: Some(Box::new(done)),
            fall_through: Some(true),
            lazy_match: false,
        }),
    );
    let trees = Trees(vec![std::rc::Rc::new(tree)]);

    let mut d = axiom(&mut fx.t, q, ty);
    let mut fd = a_function(Box::new([a_clause_with(Box::new([pat]))]));
    fd.compiled = Some(crate::monad::state::CCId(0));
    d.the_def = Defn::Function(Box::new(fd));
    ds.push(d);

    // Built before the encode call, not inside it: `a_builtin_table` allocates
    // into the same arena `encode_module` borrows.
    let bt = a_builtin_table(&mut fx, zero, suc);

    super::encode_module(
        &fx.t,
        &trees,
        &a_module(),
        &a_prefix(),
        &a_provenance(),
        &ds.iter().collect::<Vec<_>>(),
        // **The corruption fixture binds builtins on purpose.**  Both sweeps
        // below -- every prefix, and every bit of every byte -- are driven off
        // this one image, so a section that is absent from it is a section
        // neither sweep tests.  All three `Builtin` variants are here, so the
        // sweeps reach the term index, the qname index, the arity, the
        // occurrence codes and both tag bytes.
        &bt,
    )
    .expect("the corruption fixture encodes")
}

/// A `BuiltinThings` exercising all three `Builtin` variants.
///
/// `zero`/`suc` are deliberately the pair `refresh_derived_registries` reads,
/// so the install test can check that the derived cache was refreshed and not
/// merely that the map gained two keys.
fn a_builtin_table(fx: &mut F, zero: QNameId, suc: QNameId) -> crate::monad::builtin::BuiltinThings {
    use crate::monad::builtin::{Builtin, BuiltinThings, PrimFun};
    use agda_syntax::builtin::{BuiltinId, PrimitiveId, SomeBuiltin};

    let zero_term = fx.def_term(zero, &[]);
    let zero_term = fx.t.promote(zero_term);
    let suc_term = fx.def_term(suc, &[]);
    let suc_term = fx.t.promote(suc_term);
    let rel = fx.q("Rel", 900);
    let rel2 = fx.q("Rel2", 901);
    let prim = fx.q("primIMax", 902);

    let mut b = BuiltinThings::new();
    b.insert_local(
        SomeBuiltin::BuiltinName(BuiltinId::BuiltinZero),
        Builtin::Builtin(zero_term),
    );
    b.insert_local(
        SomeBuiltin::BuiltinName(BuiltinId::BuiltinSuc),
        Builtin::Builtin(suc_term),
    );
    b.insert_local(
        SomeBuiltin::PrimitiveName(PrimitiveId::PrimIMax),
        Builtin::Prim(PrimFun {
            name: prim,
            arity: 2,
            arg_occurrences: vec![
                crate::positivity::occurrence::Occurrence::StrictPos,
                crate::positivity::occurrence::Occurrence::Unused,
            ],
        }),
    );
    b.insert_local(
        SomeBuiltin::BuiltinName(BuiltinId::BuiltinRewrite),
        Builtin::BuiltinRewriteRelations([rel, rel2].into_iter().collect()),
    );
    b
}

#[test]
fn truncation_at_every_offset_is_refused_and_never_panics() {
    // `section::truncation_anywhere_is_rejected_not_panicked_on` is this
    // property for the container alone, on a two-section image built by hand.
    // This is the same property for the *whole* decoder on a real one: every
    // prefix of a valid image, not a hand-picked seven.
    let bs = a_corruptible_image();
    assert!(bs.len() > 500, "the fixture is too small to prove anything");
    for cut in 0..bs.len() {
        let mut t = Terms::new();
        assert!(
            decode_module(&bs[..cut], &mut t).is_err(),
            "a {cut}-byte prefix of a {}-byte image decoded",
            bs.len()
        );
    }
}

#[test]
fn every_single_byte_mutation_is_refused_or_safe_never_a_panic() {
    // The adversarial sweep: flip *all eight bits* of one byte, reseal so the
    // checksum passes, decode.  There is deliberately no assertion that the
    // result is an error -- some bytes are genuinely free (a `fall_through`
    // flag, padding inside a record, a spare bit of a `Modality`), and
    // demanding an error for those would be demanding that the format have no
    // slack.
    //
    // What is asserted is the thing that matters: **no panic.**  A decode that
    // succeeds still produces a signature that is internally consistent,
    // because `decode_module` builds every handle through `Terms`'s own
    // interning constructors -- so a `TermId` it returns indexes a node it
    // allocated, whatever the bytes said.
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let bodies: Vec<(SectionKind, usize)> = img
        .directory()
        .iter()
        .filter(|e| e.kind != SectionKind::HEADER)
        .map(|e| (e.kind, e.len as usize))
        .collect();
    assert!(bodies.len() > 5, "an image with almost no sections");
    // The two sections `super::trees` writes have to be in the sweep, or the
    // two stack-based decoders -- the only ones that can desynchronise a frame
    // stack from the byte stream -- are not being tested against hostile
    // input at all.
    for k in [
        SectionKind::COMPILED_CLAUSES,
        SectionKind::ARENA_PATTERN_INFOS,
    ] {
        let n = bodies
            .iter()
            .find(|(kind, _)| *kind == k)
            .map_or(0, |(_, n)| *n);
        assert!(n > 4, "{} is {n} bytes: the sweep would not reach it", k.name());
    }

    let mut ok = 0usize;
    let mut refused = 0usize;
    for (kind, len) in bodies {
        for i in 0..len {
            let b = reseal(&bs, |k, body| {
                if k == kind {
                    body[i] ^= 0xff;
                }
            });
            let mut t = Terms::new();
            match decode_module(&b, &mut t) {
                Ok(_) => ok += 1,
                Err(_) => refused += 1,
            }
        }
    }
    // Both arms have to be reachable for this test to mean anything: if
    // nothing were refused the validation would be vacuous, and if everything
    // were refused the sweep would not be exercising the success path at all.
    assert!(
        refused > 0,
        "no mutation was refused: the validation is vacuous"
    );
    assert!(
        ok + refused > 100,
        "the sweep covered only {} mutations",
        ok + refused
    );
}

#[test]
fn a_tag_byte_that_names_no_variant_is_refused() {
    // `NodeTag` is a fieldless enum with 24 of 256 valid bit patterns.  This is
    // the single most dangerous byte in the file: a `transmute` of an invalid
    // one is undefined behaviour, and it is the reason the arena's records are
    // not `bytemuck::Pod`.  Every value outside the 24 must be an error.
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let nodes = img.section(SectionKind::ARENA_NODES).unwrap().unwrap();
    assert!(nodes.len() >= 2 * 20, "the fixture has no real node");
    // Record 1 is the first node after the sentinel; `tag` is its first byte.
    let tag_at = 20;

    let mut refused = 0;
    for tag in 0u16..=255 {
        let b = reseal(&bs, |k, body| {
            if k == SectionKind::ARENA_NODES {
                body[tag_at] = tag as u8;
            }
        });
        let mut t = Terms::new();
        if decode_module(&b, &mut t).is_err() {
            // Any refusal will do; what must not happen is a decode that
            // reaches a `match` on a tag that names nothing.
            refused += 1;
        }
    }
    assert!(
        refused >= 256 - 24,
        "only {refused} of 256 tag bytes were refused; at most 24 name a variant"
    );
}

#[test]
fn a_zeroed_index_where_a_handle_is_required_is_refused() {
    // `TermId`/`SortId`/`LevelId` wrap `NonZeroU32`, and image index 0 is the
    // reserved sentinel so that a zero can mean `None` in four bytes.  A file
    // that puts a zero where a handle is required must be refused, not turned
    // into a null handle -- `Error::NullHandle` exists for exactly this.
    //
    // Every four-byte field of every node record is zeroed in turn, because
    // which fields are handles depends on the tag and this test deliberately
    // does not encode that knowledge: it asserts the weaker, checkable thing
    // (no panic) everywhere and the stronger thing (some refusal) overall.
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let n_nodes = img.section(SectionKind::ARENA_NODES).unwrap().unwrap().len() / 20;
    assert!(n_nodes >= 2);

    let mut refused = 0;
    let mut decoded = 0;
    for rec in 1..n_nodes {
        // Fields `a`, `b`, `c`, `d` sit at offsets 4, 8, 12, 16 of the
        // 20-byte record; `tag`, `flags` and `len` share the first four bytes.
        for off in [4usize, 8, 12, 16] {
            let at = rec * 20 + off;
            let b = reseal(&bs, |k, body| {
                if k == SectionKind::ARENA_NODES {
                    body[at..at + 4].copy_from_slice(&0u32.to_le_bytes());
                }
            });
            let mut t = Terms::new();
            match decode_module(&b, &mut t) {
                Ok(_) => decoded += 1,
                Err(_) => refused += 1,
            }
        }
    }
    assert!(
        refused > 0,
        "zeroing {} node fields refused nothing",
        decoded + refused
    );
}

#[test]
fn an_out_of_range_index_is_refused_rather_than_indexing_out_of_bounds() {
    // The other half of the handle story: a large value in a field that
    // indexes a table.  `Error::BadIndex` rather than a panic on a slice index,
    // and rather than a wrap-around into a different entry.
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let n_nodes = img.section(SectionKind::ARENA_NODES).unwrap().unwrap().len() / 20;

    let mut refused = 0;
    for rec in 1..n_nodes {
        for off in [4usize, 8, 12, 16] {
            let at = rec * 20 + off;
            let b = reseal(&bs, |k, body| {
                if k == SectionKind::ARENA_NODES {
                    body[at..at + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
                }
            });
            let mut t = Terms::new();
            if decode_module(&b, &mut t).is_err() {
                refused += 1;
            }
        }
    }
    assert!(refused > 0, "no out-of-range index was refused");
}

#[test]
fn a_section_present_in_the_file_but_absent_from_the_checksum_table_is_refused() {
    // A silently ignored section is a silently dropped definition.  The
    // symmetric case -- named in the table, absent from the file -- is
    // `BadSectionTable` too.
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let (_, module, _) = read_header_section(&img).unwrap();
    let kinds: Vec<SectionKind> = img
        .directory()
        .iter()
        .map(|e| e.kind)
        .filter(|k| *k != SectionKind::HEADER)
        .collect();

    let mut secs = Sections::default();
    for k in &kinds {
        secs.push(*k, img.section(*k).unwrap().unwrap().to_vec());
    }
    // Drop the *last* section from the checksum table while leaving it in the
    // file.
    let mut w = bytes::Writer::new();
    w.u64(SHAPE_HASH);
    tables::enc_module_name(&mut w, &module).unwrap();
    let mut sums = std::mem::take(&mut secs.sums);
    let dropped = sums.pop().expect("at least one section");
    w.seq(sums.iter(), |w, (k, s)| {
        w.u32(*k);
        w.u64(*s);
    });
    secs.b.push(SectionKind::HEADER, w.into_vec());
    let b = secs.b.finish(&a_prefix()).unwrap();

    let mut t = Terms::new();
    assert_eq!(
        decode_module(&b, &mut t).err(),
        Some(Error::BadSectionTable { kind: dropped.0 }),
        "a section outside the checksum table was accepted"
    );
}

#[test]
fn a_provenance_from_a_different_option_set_is_a_different_image() {
    // The CLI compares the fingerprint itself (see `agda-cli`'s `iface`); what
    // is checked here is that the format carries it faithfully and that it is
    // covered by a checksum, so a file whose fingerprint was edited to match is
    // rejected before the comparison ever happens.
    let (fx, ds) = sharing_module();
    let ds: Vec<&Definition> = ds.iter().collect();
    let mut p = a_provenance();
    p.options_hash = 0x1111_1111_1111_1111;
    let bs = encode_module(&fx.t, &(), &a_module(), &a_prefix(), &p, &ds, &no_builtins()).unwrap();

    let mut t = Terms::new();
    assert_eq!(
        decode_module(&bs, &mut t).unwrap().options_hash,
        0x1111_1111_1111_1111
    );

    // Editing the fingerprint in place breaks the OPTIONS checksum.
    let img = section::Image::parse(&bs).unwrap();
    let at = img
        .directory()
        .iter()
        .find(|e| e.kind == SectionKind::OPTIONS)
        .expect("an OPTIONS section")
        .offset as usize;
    let mut edited = bs.clone();
    edited[at..at + 8].copy_from_slice(&0x2222_2222_2222_2222u64.to_le_bytes());
    let mut t = Terms::new();
    assert!(
        matches!(decode_module(&edited, &mut t), Err(Error::Checksum { .. })),
        "an edited option fingerprint was not a checksum error"
    );
}

#[test]
fn an_uncertified_image_decodes_and_carries_no_certificate() {
    // The format can say "this module was not certified", and it must: a reader
    // that could not tell the difference between "no certificate" and "a
    // certificate I could not read" would have to guess, and one of the two
    // guesses is a wrong accept.
    let (fx, ds) = sharing_module();
    let ds: Vec<&Definition> = ds.iter().collect();
    let mut p = a_provenance();
    p.certificate = None;
    let bs = encode_module(&fx.t, &(), &a_module(), &a_prefix(), &p, &ds, &no_builtins()).unwrap();
    let mut t = Terms::new();
    assert!(decode_module(&bs, &mut t).unwrap().certificate.is_none());

    // ... and the certified image is genuinely distinguishable.
    let bs = encode_module(&fx.t, &(), &a_module(), &a_prefix(), &a_provenance(), &ds, &no_builtins()).unwrap();
    let mut t = Terms::new();
    let rows = decode_module(&bs, &mut t).unwrap().certificate.unwrap();
    assert_eq!(rows.rows(), a_provenance().certificate.unwrap().as_slice());
}

#[test]
fn the_cheap_probe_never_reaches_the_certificate() {
    // `read_probe` does not verify checksums, so anything it returns is fit
    // only for a conservative *stale* answer.  If it could see the certificate,
    // a corrupt file could manufacture an accept.  This pins the API shape that
    // makes that impossible: `Probe` has no certificate field, and the only way
    // to a `CertificateRecord` is `decode_module`.
    let bs = a_corruptible_image();
    let probe = read_probe(&bs).unwrap();
    assert_eq!(probe.options_hash, a_provenance().options_hash);
    assert_eq!(probe.imported_modules, a_provenance().imported_modules);
    // The type has no `certificate` field at all; if one is ever added, this
    // destructuring stops compiling, which is the point.
    let Probe {
        header: _,
        module: _,
        options_hash: _,
        imported_modules: _,
        unresolved: _,
        // Unverified like the rest: an importer re-reads both from
        // `decode_module_lazy` before believing either.
        top_level: _,
        deps: _,
    } = probe;
}

#[test]
fn an_image_from_a_different_shape_hash_is_refused() {
    // The belt to `FORMAT_ID`'s braces: a build that added a `Defn` constructor
    // and forgot to bump the version still writes a different `SHAPE_HASH`, so
    // its images are refused rather than read with the codes shifted by one.
    let bs = a_corruptible_image();
    let at = shape_hash_offset(&bs);
    let mut edited = bs.clone();
    edited[at..at + 8].copy_from_slice(&(SHAPE_HASH ^ 1).to_le_bytes());
    let mut t = Terms::new();
    match decode_module(&edited, &mut t) {
        // The shape hash is checked *before* the checksum table, and that order
        // is the right one: the shape hash says whether the checksum table
        // means what this build thinks it means.
        Err(Error::ShapeMismatch { .. }) => {}
        Err(e) => panic!("expected a shape mismatch, got {e:?}"),
        Ok(_) => panic!("an image with a foreign shape hash decoded"),
    }
    // The cheap probe refuses it too, so a staleness check cannot be fooled
    // into reading a foreign generation's options.
    assert!(matches!(
        read_probe(&edited),
        Err(Error::ShapeMismatch { .. })
    ));
}

#[test]
fn a_tree_deeper_than_the_limit_is_refused_before_anything_has_to_drop_it() {
    // The decoders in `super::trees` are iterative, so a deep tree does not
    // overflow the stack *while it is being decoded*.  It overflows afterwards,
    // when the value is released, because `CompiledClauses` and `Pattern` are
    // boxed recursive types with the compiler's **derived** drop glue.  A file
    // that decodes successfully and then kills the process on the way out is
    // not an acceptable outcome, so the depth is bounded.
    //
    // The image is built by hand rather than by encoding a deep tree, because
    // building one in memory would hit the same derived `Drop` on the way out
    // of this test.
    let bs = a_corruptible_image();
    let deep = reseal(&bs, |k, body| {
        if k == SectionKind::COMPILED_CLAUSES {
            let mut w = bytes::Writer::new();
            w.uvar(1); // one tree
            // `MAX_DEPTH + 2` nested `Case`s, each with exactly one
            // constructor branch, then a `Fail` leaf.
            for _ in 0..(super::trees::MAX_DEPTH + 2) {
                w.u8(0); // CC_CASE
                tables::enc_arg_info(&mut w, &default_arg_info());
                w.uvar(0); // the argument index
                w.bool(false); // proj_patterns
                w.bool(false); // lazy_match
                w.opt(None::<bool>, bytes::Writer::bool); // fall_through
                w.uvar(1); // one constructor branch
                w.uvar(0); // its qname index
                w.uvar(0); // its arity
                w.bool(false); // no eta branch
                w.uvar(0); // no literal branches
                w.bool(false); // no catch-all
            }
            w.u8(2); // CC_FAIL
            w.uvar(0); // no bound variables
            *body = w.into_vec();
        }
    });
    let mut t = Terms::new();
    assert!(
        matches!(decode_module(&deep, &mut t), Err(Error::TooDeep { .. })),
        "a tree past the depth limit was decoded"
    );

    // And the limit is not so tight that anything real trips it: the fixture,
    // which has a real case tree and a nested pattern in it, still decodes.
    let mut t = Terms::new();
    assert!(decode_module(&bs, &mut t).is_ok());
}

/* -------------------------------------------------------------------------- */
/* The lazy load                                                              */
/* -------------------------------------------------------------------------- */

/// The lazy load agrees with the eager one about what a valid image *says*.
///
/// The cheap half of the contract: on an image both accept, every field the
/// warm path reads has to match, or `iface::load`'s re-assertion against the
/// probe would be comparing against the wrong thing.
#[test]
fn a_lazy_load_reads_the_same_facts_as_an_eager_one() {
    let bs = a_corruptible_image();
    let mut t = Terms::new();
    let eager = decode_module(&bs, &mut t).expect("the fixture decodes eagerly");
    let lazy = decode_module_lazy(bs.clone()).expect("the fixture decodes lazily");

    assert_eq!(lazy.header, eager.header, "header");
    assert_eq!(lazy.module, eager.module, "module name");
    assert_eq!(lazy.options_hash, eager.options_hash, "option fingerprint");
    assert_eq!(
        lazy.imported_modules, eager.imported_modules,
        "the recorded cone"
    );
    assert_eq!(lazy.unresolved, eager.unresolved, "the unresolved list");
    assert_eq!(
        lazy.certificate.is_some(),
        eager.certificate.is_some(),
        "whether there is a certificate"
    );
    assert_eq!(
        lazy.certificate.as_ref().map(CertificateRecord::rows),
        eager.certificate.as_ref().map(CertificateRecord::rows),
        "the certificate rows: a warm run prints these"
    );
    // The count the lazy path reports comes from the region table rather than
    // from a decoded vector.  If those two ever disagree the `-v1` line is a
    // lie, and worse, the phase-2 slot vector would be the wrong length.
    assert_eq!(
        lazy.def_count,
        eager.defs.len(),
        "definition count: region table vs decoded vector"
    );
    assert_eq!(lazy.shared, eager.shared, "the shared region");
    assert_eq!(lazy.regions, eager.regions, "the per-definition regions");
    assert_eq!(lazy.image_len(), bs.len(), "the retained image length");
}

/// **The soundness property.**  A lazily minted certificate has passed every
/// check an eagerly minted one passed.
///
/// The worry the lazy path raises is precisely this: it materialises nothing,
/// so it runs fewer checks, so does it hand out a `CertificateRecord` on a file
/// [`decode_module`] would have refused?  For the checks that gate a
/// certificate -- the magic and format id, the shape hash, and **every section
/// checksum** -- it must not, and this is the sweep that says so.
///
/// The method is `reseal`'s: mutate a byte, recompute the checksum table so the
/// mutation actually reaches the decoder, and run both loads.  Without the
/// reseal this would be a test of `fnv1a` twice over.
///
/// Note what is deliberately *not* asserted: that the two agree on every
/// refusal.  They must not.  A bad node tag is an error for the eager load and
/// a non-event for the lazy one, because the lazy one builds no node -- that is
/// the entire point of phase 2, and demanding agreement there would be
/// demanding that phase 2 do the work it exists to avoid.
#[test]
fn a_lazy_certificate_passed_every_gate_an_eager_one_passed() {
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let bodies: Vec<(SectionKind, usize)> = img
        .directory()
        .iter()
        .filter(|e| e.kind != SectionKind::HEADER)
        .map(|e| (e.kind, e.len as usize))
        .collect();
    assert!(bodies.len() > 5, "an image with almost no sections");

    let mut lazy_ok = 0usize;
    let mut lazy_refused = 0usize;
    let mut both_refused = 0usize;
    for (kind, len) in bodies {
        for i in 0..len {
            let b = reseal(&bs, |k, body| {
                if k == kind {
                    body[i] ^= 0xff;
                }
            });
            let mut t = Terms::new();
            let eager = decode_module(&b, &mut t);
            // No panic, on any mutation of any section: same bar the eager
            // sweep holds itself to.
            let lazy = decode_module_lazy(b.clone());
            match (&eager, &lazy) {
                (Err(e), Ok(_)) => {
                    // The lazy load accepted something the eager load refused.
                    // Sound exactly when the refusal was not one of the gates a
                    // certificate rests on.
                    assert!(
                        !matches!(
                            e,
                            Error::BadMagic
                                | Error::VersionMismatch { .. }
                                | Error::ShapeMismatch { .. }
                                | Error::Checksum { .. }
                                | Error::BadSectionTable { .. }
                        ),
                        "a lazy load minted a certificate past a gate the eager \
                         load refused at: {e:?} (section {}, byte {i})",
                        kind.name()
                    );
                    lazy_ok += 1;
                }
                (Err(_), Err(_)) => {
                    both_refused += 1;
                    lazy_refused += 1;
                }
                (Ok(_), Err(_)) => {
                    // Allowed in principle -- the lazy path checks the region
                    // table against the definition index, which the eager path
                    // reaches by a different route -- and worth counting.
                    lazy_refused += 1;
                }
                (Ok(_), Ok(_)) => lazy_ok += 1,
            }
        }
    }
    // Both arms reachable, or the sweep is vacuous in the same way the eager
    // one would be.
    assert!(
        lazy_refused > 0,
        "the lazy load refused nothing: its validation is vacuous"
    );
    assert!(
        both_refused > 0,
        "no mutation was refused by both: the shared prologue is not under test"
    );
    assert!(
        lazy_ok + lazy_refused > 100,
        "the sweep covered only {} mutations",
        lazy_ok + lazy_refused
    );
}

/// A corrupt *section body* is refused by the lazy load, not merely by the
/// eager one.
///
/// This is the previous test's property stated positively and without the
/// reseal, because here the point is that the checksum machinery runs at all.
#[test]
fn the_lazy_load_checks_every_section_checksum() {
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let kinds: Vec<SectionKind> = img
        .directory()
        .iter()
        .map(|e| e.kind)
        .filter(|k| *k != SectionKind::HEADER)
        .collect();
    assert!(!kinds.is_empty());

    let mut checked = 0;
    for k in kinds {
        // Mutate a body *without* resealing: the checksum table still describes
        // the old bytes, so this is exactly the bit-rot case.
        let (off, len) = {
            let img = section::Image::parse(&bs).unwrap();
            let e = img.directory().iter().find(|e| e.kind == k).unwrap();
            (e.offset as usize, e.len as usize)
        };
        if len == 0 {
            continue;
        }
        let mut b = bs.clone();
        b[off] ^= 0xff;
        // `LazyModule` holds an image and is deliberately not `Debug`, so this
        // is a `match` rather than an `unwrap_err`.
        match decode_module_lazy(b) {
            Ok(_) => panic!("a corrupt {} body was accepted by the lazy load", k.name()),
            Err(err) => assert!(
                matches!(err, Error::Checksum { .. }),
                "{} corrupted, but the error was {err:?} rather than a checksum \
                 failure -- the checksum pass is not running first",
                k.name()
            ),
        }
        checked += 1;
    }
    assert!(checked > 3, "only {checked} sections were exercised");
}

/// The lazy load refuses a file that is not one of ours at all.
#[test]
fn the_lazy_load_refuses_a_file_that_is_not_an_interface() {
    // The refusal comes from the 24-byte prefix, which carries the format id:
    // `Container(WrongFormat { .. })`.  That is the *first* gate, before the
    // shape hash and before any checksum, and it is the one that stops an
    // upstream `.agdai` -- or a JPEG -- from being read as one of ours.
    match decode_module_lazy(b"not an interface, not even close".to_vec()) {
        Ok(_) => panic!("arbitrary bytes were accepted as an interface"),
        Err(err) => assert!(
            matches!(
                err,
                Error::BadMagic
                    | Error::Truncated { .. }
                    | Error::Container(base::Error::WrongFormat { .. })
            ),
            "expected a format-id, magic or truncation failure, got {err:?}"
        ),
    }
    // And the empty file, which is what a half-written cache entry looks like.
    assert!(
        decode_module_lazy(Vec::new()).is_err(),
        "the empty file was accepted"
    );
}

/// `force` reaches the same definitions the eager path would have.
///
/// The escape hatch has to actually work, or a caller that starts lazily and
/// discovers it needs the definitions is stuck.
#[test]
fn a_lazy_load_can_still_be_forced() {
    let bs = a_corruptible_image();
    let lazy = decode_module_lazy(bs.clone()).expect("the fixture decodes lazily");
    let mut t1 = Terms::new();
    let forced = lazy.force(&mut t1).expect("forcing works");
    let mut t2 = Terms::new();
    let eager = decode_module(&bs, &mut t2).expect("the fixture decodes eagerly");
    assert_eq!(forced.defs.len(), eager.defs.len());
    assert_eq!(forced.regions, eager.regions);
    assert_eq!(forced.defs.len(), lazy.def_count);
}

/// The lazy load's slot vector is the shape a `Signature` wants.
///
/// [`LazyModule::undecoded_slots`] is the thing cross-module warm loading will
/// call, and it has to agree with the eager path's version of the same list --
/// otherwise the two routes into a signature disagree about where a definition
/// lives in the image.
#[test]
fn the_lazy_slot_vector_matches_the_eager_one() {
    use crate::monad::base::ModuleId;
    use crate::monad::state::DefSlot;

    let bs = a_corruptible_image();
    let mut t = Terms::new();
    let eager = decode_module(&bs, &mut t).expect("the fixture decodes eagerly");
    let lazy = decode_module_lazy(bs).expect("the fixture decodes lazily");

    let m = ModuleId(0);
    let a = eager.undecoded_slots(m);
    let b = lazy.undecoded_slots(m);
    assert_eq!(a.len(), b.len(), "slot count");
    assert!(!a.is_empty(), "the fixture has no definitions to slot");
    for (x, y) in a.iter().zip(b.iter()) {
        match (x, y) {
            (
                DefSlot::Undecoded {
                    module: m1,
                    range: r1,
                },
                DefSlot::Undecoded {
                    module: m2,
                    range: r2,
                },
            ) => {
                assert_eq!(m1, m2);
                assert_eq!(r1, r2, "the node range differs between the two routes");
            }
            _ => panic!("undecoded_slots produced a decoded slot"),
        }
    }
}

/// **The ordering invariant.** A certificate is never read out of bytes whose
/// checksum has not been verified — on either decoder.
///
/// `pass_the_gates` exists to make this one fact rather than two, and this is
/// the test that would catch it becoming two again. The method: corrupt the
/// `OPTIONS` body, which is where the certificate rows live, and do *not*
/// reseal. If the checksum pass runs first, both decoders report a
/// `Checksum` error and neither has looked at the rows. If either one reads
/// the options section first, it fails somewhere inside the provenance decoder
/// instead -- or worse, succeeds with rows from a corrupt body.
#[test]
fn a_certificate_is_not_read_before_the_checksums() {
    let bs = a_corruptible_image();
    let img = section::Image::parse(&bs).unwrap();
    let e = *img
        .directory()
        .iter()
        .find(|e| e.kind == SectionKind::OPTIONS)
        .expect("the fixture has an OPTIONS section");
    assert!(e.len > 0, "the OPTIONS section is empty");
    // The fixture must actually carry a certificate, or this test is checking
    // the ordering of a read that never happens.
    {
        let mut t = Terms::new();
        let d = decode_module(&bs, &mut t).expect("the fixture decodes");
        assert!(
            d.certificate.is_some(),
            "the fixture records no certificate: this test would be vacuous"
        );
    }

    let mut b = bs.clone();
    b[e.offset as usize] ^= 0xff;

    let mut t = Terms::new();
    match decode_module(&b, &mut t) {
        Ok(_) => panic!("the eager load accepted a corrupt OPTIONS body"),
        Err(err) => assert!(
            matches!(err, Error::Checksum { .. }),
            "eager: expected a checksum failure before the options were read, \
             got {err:?}"
        ),
    }
    match decode_module_lazy(b) {
        Ok(_) => panic!("the lazy load accepted a corrupt OPTIONS body"),
        Err(err) => assert!(
            matches!(err, Error::Checksum { .. }),
            "lazy: expected a checksum failure before the options were read, \
             got {err:?}"
        ),
    }
}

/* -------------------------------------------------------------------------- */
/* WARNINGS                                                                   */
/* -------------------------------------------------------------------------- */
//
// The `WARNINGS` section carries the warning report the writing run printed,
// rendered, so a warm load prints what the cold check printed.  It is unlike
// every other section in one way that matters: its bytes go **straight to a
// terminal**.  So it needs the same corruption coverage as the rest, plus one
// check nothing else needs -- that it is UTF-8 -- and the coverage has to be
// on the *lazy* decoder as well, because `iface::load` uses that one.

#[test]
fn the_warnings_section_round_trips_through_both_decoders() {
    let mut fx = f();
    let q = fx.q("w", 1);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);

    let img = section::Image::parse(&bs).unwrap();
    assert!(
        img.section(SectionKind::WARNINGS).unwrap().is_some(),
        "the fixture warns, so the section must be present"
    );

    let mut t = Terms::new();
    assert_eq!(
        decode_module(&bs, &mut t).unwrap().warnings,
        a_provenance().warnings,
        "the eager decoder lost the warning report"
    );
    assert_eq!(
        decode_module_lazy(bs).unwrap().warnings,
        a_provenance().warnings,
        "the lazy decoder lost it -- and the lazy decoder is the one \
         `iface::load` uses, so this is the path that reaches a terminal"
    );
}

#[test]
fn a_module_that_warns_about_nothing_carries_no_warnings_section() {
    // 131 of the 142 `test/Succeed` modules that get an interface.
    // `push_nonempty` must skip the *checksum* along with the body:
    // `check_checksums` requires every kind in the table to be present in the
    // file, so a checksum recorded for an unwritten section would be a
    // `BadSectionTable` on every load -- which would make this the most
    // expensive empty string in the program.
    let mut fx = f();
    let q = fx.q("quiet", 2);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = super::encode_module(
        &fx.t,
        &(),
        &a_module(),
        &a_prefix(),
        &a_provenance_without_warnings(),
        &[&d],
        &no_builtins(),
    )
    .unwrap();

    let img = section::Image::parse(&bs).unwrap();
    assert!(
        img.section(SectionKind::WARNINGS).unwrap().is_none(),
        "an empty report must not cost a section"
    );
    let mut t = Terms::new();
    assert_eq!(decode_module(&bs, &mut t).unwrap().warnings, "");
    assert_eq!(decode_module_lazy(bs).unwrap().warnings, "");
}

#[test]
fn a_resealed_warnings_section_is_utf8_checked_by_both_decoders() {
    // The adversarial case: `reseal` recomputes the checksum table, so the
    // mutation is invisible to `check_checksums` and the decoder is what has to
    // cope.  Three things must hold for every mutation:
    //
    //  1. no panic;
    //  2. a byte sequence that is not UTF-8 is `Error::BadUtf8`, not
    //     `from_utf8_lossy` -- which would accept every one of these and put
    //     U+FFFD into a `.warn` comparison and call it a match;
    //  3. the eager and lazy decoders agree, because only the lazy one is on
    //     the path that prints.
    let mut fx = f();
    let q = fx.q("w", 3);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);
    let len = section::Image::parse(&bs)
        .unwrap()
        .section(SectionKind::WARNINGS)
        .unwrap()
        .unwrap()
        .len();
    assert!(len > 8, "the fixture's report is too short to corrupt");

    let mut refused = 0usize;
    let mut accepted = 0usize;
    // 0x80, 0xc0 and 0xff cannot stand alone in UTF-8, so replacing an ASCII
    // byte with one of them is always invalid; 0x00 is valid and must survive.
    for i in 0..len {
        for byte in [0x00u8, 0x80, 0xc0, 0xff] {
            let b = reseal(&bs, |k, body| {
                if k == SectionKind::WARNINGS {
                    body[i] = byte;
                }
            });
            let mut t = Terms::new();
            let eager = decode_module(&b, &mut t);
            let lazy = decode_module_lazy(b);
            assert_eq!(
                eager.is_err(),
                lazy.is_err(),
                "byte {i} = {byte:#x}: the two decoders disagree about a \
                 corrupt warning report, and only the lazy one prints it"
            );
            match eager {
                Err(e) => {
                    assert!(
                        matches!(e, Error::BadUtf8 { what: "WARNINGS" }),
                        "byte {i} = {byte:#x}: refused for the wrong reason: {e:?}"
                    );
                    refused += 1;
                }
                Ok(dec) => {
                    // A `String` by construction; assert it is the *mutated*
                    // one, so this cannot pass by the mutation being lost.
                    assert_eq!(dec.warnings.as_bytes()[i], byte);
                    assert_eq!(lazy.unwrap().warnings.as_bytes()[i], byte);
                    accepted += 1;
                }
            }
        }
    }
    assert_eq!(refused, len * 3, "a non-UTF-8 report was accepted");
    assert_eq!(accepted, len, "a NUL byte is valid UTF-8 and must survive");
}

#[test]
fn a_warnings_section_is_not_read_before_its_checksum() {
    // The `WARNINGS` bytes are written to a terminal, so they are the one
    // section for which "read after `check_checksums`" is not only about the
    // certificate.  `pass_the_gates` reads them at step 4; this is what says
    // so, by corrupting the body *without* resealing.
    let mut fx = f();
    let q = fx.q("w", 5);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);
    let img = section::Image::parse(&bs).unwrap();
    let e = *img
        .directory()
        .iter()
        .find(|e| e.kind == SectionKind::WARNINGS)
        .expect("the fixture warns");

    let mut bad = bs.clone();
    bad[e.offset as usize] = 0xff;
    let mut t = Terms::new();
    match decode_module(&bad, &mut t) {
        Ok(_) => panic!("a corrupt WARNINGS body was accepted"),
        Err(err) => assert!(
            matches!(err, Error::Checksum { kind, .. } if kind == SectionKind::WARNINGS.0),
            "expected the checksum to catch it before the UTF-8 check, \
             got {err:?}"
        ),
    }
    match decode_module_lazy(bad) {
        Ok(_) => panic!("the lazy load accepted a corrupt WARNINGS body"),
        Err(err) => assert!(
            matches!(err, Error::Checksum { kind, .. } if kind == SectionKind::WARNINGS.0),
            "lazy: {err:?}"
        ),
    }
}

/* -------------------------------------------------------------------------- */
/* BUILTINS                                                                   */
/* -------------------------------------------------------------------------- */
//
// `iBuiltin` is the section whose absence is a *wrong answer* rather than a
// slow one: a warm-loaded `Agda.Builtin.Nat` whose `BUILTIN SUC` did not travel
// does not reduce, and nothing in the image can be scanned to recover it,
// because `i0` and `i1` are constructors.  See `super::builtins`.
//
// The two adversarial sweeps -- `truncation_at_every_offset_*` and
// `every_single_byte_mutation_*` -- cover this section too, because
// `a_corruptible_image` binds all three `Builtin` variants.  What is here is
// what a generic sweep cannot assert: that the *values* survive, that the
// install reaches the derived cache, and that each named refusal fires.

/// The image a builtin test works on, plus the names it bound.
struct BuiltinFixture {
    bytes: Vec<u8>,
    zero: QName,
    suc: QName,
}

fn a_module_that_binds_builtins() -> BuiltinFixture {
    let mut fx = f();
    let q = fx.q("h", 10);
    let ty = fx.set_ty(0);
    let zero = fx.q("zero", 11);
    let suc = fx.q("suc", 12);
    let d = axiom(&mut fx.t, q, ty);
    let bt = a_builtin_table(&mut fx, zero, suc);
    let bytes = super::encode_module(
        &fx.t,
        &(),
        &a_module(),
        &a_prefix(),
        &a_provenance(),
        &[&d],
        &bt,
    )
    .expect("encode");
    BuiltinFixture {
        bytes,
        zero: fx.t.qname(zero).clone(),
        suc: fx.t.qname(suc).clone(),
    }
}

#[test]
fn every_builtin_variant_round_trips() {
    use crate::monad::builtin::Builtin;
    use agda_syntax::builtin::{BuiltinId, PrimitiveId, SomeBuiltin};

    let fx = a_module_that_binds_builtins();
    let mut t2 = Terms::new();
    let out = decode_module(&fx.bytes, &mut t2).expect("decode");
    let by: std::collections::BTreeMap<_, _> = out.builtins.into_iter().collect();
    assert_eq!(by.len(), 4, "every binding must come back");

    // The two term bindings are `Def q []`, so what must survive is the *name*:
    // it is what `get_builtin_name` reads and what `set_nat_constructors` is
    // handed.  Comparing the `TermId` would prove nothing -- it indexes a
    // different arena.
    for (b, want) in [
        (BuiltinId::BuiltinZero, &fx.zero),
        (BuiltinId::BuiltinSuc, &fx.suc),
    ] {
        match by.get(&SomeBuiltin::BuiltinName(b)) {
            Some(Builtin::Builtin(term)) => {
                let got = crate::monad::builtin::get_prim_name(&t2, term.get())
                    .expect("the binding is a `Def`, so it has a name");
                assert_eq!(
                    t2.qname(got).name.id,
                    want.name.id,
                    "{b:?} came back bound to a different name"
                );
            }
            other => panic!("{b:?} came back as {other:?}"),
        }
    }

    match by.get(&SomeBuiltin::PrimitiveName(PrimitiveId::PrimIMax)) {
        Some(Builtin::Prim(pf)) => {
            assert_eq!(pf.arity, 2);
            assert_eq!(
                pf.arg_occurrences,
                vec![
                    crate::positivity::occurrence::Occurrence::StrictPos,
                    crate::positivity::occurrence::Occurrence::Unused,
                ],
                "the occurrence codes must survive"
            );
        }
        other => panic!("primIMax came back as {other:?}"),
    }

    match by.get(&SomeBuiltin::BuiltinName(BuiltinId::BuiltinRewrite)) {
        Some(Builtin::BuiltinRewriteRelations(qs)) => {
            assert_eq!(qs.len(), 2, "both relation symbols must survive");
        }
        other => panic!("BUILTIN REWRITE came back as {other:?}"),
    }
}

#[test]
fn a_module_that_binds_no_builtin_carries_no_builtins_section() {
    let mut fx = f();
    let q = fx.q("w", 5);
    let ty = fx.set_ty(0);
    let d = axiom(&mut fx.t, q, ty);
    let bs = encode(&fx.t, &[&d]);
    let img = section::Image::parse(&bs).unwrap();
    assert!(
        img.section(SectionKind::BUILTINS).unwrap().is_none(),
        "an empty builtin table must not cost a section -- it is the case for \
         all but a handful of modules, and an empty `seq` is still a byte"
    );
    let mut t2 = Terms::new();
    let out = decode_module(&bs, &mut t2).expect("decode");
    assert!(out.builtins.is_empty());
}

#[test]
fn installing_an_image_merges_its_builtins_and_refreshes_the_derived_cache() {
    use agda_syntax::builtin::{BuiltinId, SomeBuiltin};

    let fx = a_module_that_binds_builtins();
    let mut st = crate::monad::state::TCState::new();
    assert!(
        st.reduce_cache_mut().nat_constructors().is_none(),
        "the fixture must start with no nat constructors, or it proves nothing"
    );

    let decoded = decode_module(&fx.bytes, &mut st.terms).expect("decode");
    decoded.install_into(&mut st).expect("install");

    // The merge goes into the *imported* half, which is what
    // `Interaction/Imports.hs` does: `get` sees it, `get_local` does not.
    assert!(
        st.builtins()
            .get(SomeBuiltin::BuiltinName(BuiltinId::BuiltinSuc))
            .is_some(),
        "an installed image's builtins must be visible through `get`"
    );
    assert!(
        st.builtins()
            .get_local(SomeBuiltin::BuiltinName(BuiltinId::BuiltinSuc))
            .is_none(),
        "they are the importer's *imported* half, not its local one"
    );

    // And the derived cache -- which is the whole point.  A merge that left
    // this stale would register `BUILTIN SUC` while `reduce` went on believing
    // there was none: the failure this section exists to prevent, moved one
    // step later.
    assert!(
        st.reduce_cache_mut().nat_constructors().is_some(),
        "`refresh_derived_registries` must have run: the literal/constructor \
         duality in `reduce` reads this cache, not the table"
    );
}

#[test]
fn a_tampered_builtins_body_is_a_checksum_error_not_a_wrong_binding() {
    let fx = a_module_that_binds_builtins();
    let img = section::Image::parse(&fx.bytes).unwrap();
    let e = *img
        .directory()
        .iter()
        .find(|e| e.kind == SectionKind::BUILTINS)
        .expect("the fixture binds builtins");

    for off in 0..e.len as usize {
        let mut bad = fx.bytes.clone();
        bad[e.offset as usize + off] ^= 0xff;
        let mut t = Terms::new();
        match decode_module(&bad, &mut t) {
            Ok(_) => panic!("a corrupt BUILTINS body was accepted at +{off}"),
            Err(err) => assert!(
                matches!(err, Error::Checksum { kind, .. } if kind == SectionKind::BUILTINS.0),
                "at +{off}: expected the checksum to catch it, got {err:?}"
            ),
        }
        match decode_module_lazy(bad) {
            Ok(_) => panic!("the lazy load accepted a corrupt BUILTINS body at +{off}"),
            Err(err) => assert!(
                matches!(err, Error::Checksum { kind, .. } if kind == SectionKind::BUILTINS.0),
                "lazy, at +{off}: {err:?}"
            ),
        }
    }
}

#[test]
fn a_resealed_builtins_section_with_an_unknown_pragma_name_is_refused() {
    // The point of keying by string: a name this build does not know is a
    // refusal, where a shifted *discriminant* would have been a silently
    // different builtin.  `reseal` recomputes the checksum table, so the
    // mutation genuinely reaches the decoder rather than being caught by
    // `fnv1a` first -- which is what the corruption tests were accidentally
    // testing before the helper existed.
    let fx = a_module_that_binds_builtins();
    let bad = reseal(&fx.bytes, |k, body| {
        if k == SectionKind::BUILTINS {
            // `[seq len][str len]["REWRITE"]...`: byte 2 is the first letter of
            // the first key, and the sort is by spelling, so "REWRITE" is it.
            assert_eq!(&body[2..9], b"REWRITE", "the fixture's layout moved");
            body[2] = b'Q';
        }
    });
    let mut t = Terms::new();
    match decode_module(&bad, &mut t) {
        Ok(_) => panic!("an unknown builtin name was accepted"),
        Err(err) => assert!(
            matches!(err, Error::Unsupported { what } if what.contains("does not know")),
            "got {err:?}"
        ),
    }
}

#[test]
fn a_resealed_builtins_section_with_a_bad_value_tag_is_refused() {
    let fx = a_module_that_binds_builtins();
    let bad = reseal(&fx.bytes, |k, body| {
        if k == SectionKind::BUILTINS {
            // After `[seq len][str len]["REWRITE"]` comes the value tag.
            assert_eq!(&body[2..9], b"REWRITE", "the fixture's layout moved");
            body[9] = 0x7f;
        }
    });
    let mut t = Terms::new();
    match decode_module(&bad, &mut t) {
        Ok(_) => panic!("a bad `Builtin` tag was accepted"),
        Err(err) => assert!(
            matches!(err, Error::BadTag { what, .. } if what == "Builtin"),
            "got {err:?}"
        ),
    }
}

#[test]
fn a_builtin_index_past_the_tables_it_names_is_refused() {
    // A deserialised interface is validated, not trusted: the node index a
    // `Builtin::Builtin` carries and the qname index a `Prim` carries are both
    // attacker-controlled, and an out-of-range one must be `BadIndex` rather
    // than a fabricated handle.  Driven through `builtins::decode` directly,
    // so the index under test is exactly the one the assertion names rather
    // than whatever a byte flip happened to land on.
    use super::builtins;
    use super::bytes::Writer;

    let node = |i: u32| -> super::Result<crate::syntax_internal::TermId> {
        Err(Error::BadIndex {
            what: "builtin term",
            i,
        })
    };
    let qname =
        |i: u32| -> super::Result<QNameId> { Err(Error::BadIndex { what: "qname", i }) };

    // A term binding whose node index is past the end.
    let mut w = Writer::new();
    w.uvar(1);
    w.str("ZERO");
    w.u8(0);
    w.uvar(9999);
    assert!(
        matches!(
            builtins::decode(&w.into_vec(), node, qname),
            Err(Error::BadIndex { what: "builtin term", .. })
        ),
        "an out-of-range builtin term index must be refused"
    );

    // A `primitive` binding whose qname index is past the end.
    let mut w = Writer::new();
    w.uvar(1);
    w.str("primIMax");
    w.u8(1);
    w.uvar(9999);
    w.uvar(0);
    w.uvar(0);
    assert!(
        matches!(
            builtins::decode(&w.into_vec(), node, qname),
            Err(Error::BadIndex { what: "qname", .. })
        ),
        "an out-of-range primitive name index must be refused"
    );

    // Trailing bytes are a refusal too: `Reader::finish` is what stops a
    // section from carrying a payload nothing read.
    let mut w = Writer::new();
    w.uvar(0);
    w.u8(0xaa);
    assert!(
        builtins::decode(&w.into_vec(), node, qname).is_err(),
        "a BUILTINS section with trailing bytes must be refused"
    );
}

/// `iPatternSyns` in the `SCOPE` section: every node kind a `Pattern<Void>`
/// can hold, with nested arguments, named arguments and record fields, comes
/// back equal.
#[test]
fn scope_pattern_synonyms_round_trip() {
    use agda_syntax::abstract_syntax::name::AmbiguousQName;
    use agda_syntax::abstract_syntax::{pat, BindName, Pattern, PatternSynDefn, Void};
    use agda_syntax::common::{
        default_arg_info, kw_range, Arg, Hiding, Named, Origin, ProjOrigin, Ranged, WithHiding,
        WithOrigin,
    };
    use agda_syntax::concrete::FieldAssignment;
    use agda_syntax::info::{ConPatInfo, PatInfo};

    let var = |s: &str, id| Pattern::<Void>::VarP(Box::new(BindName(a_name(s, id))));
    let arg = |p: Pattern<Void>| Arg {
        info: default_arg_info(),
        thing: Named { name: None, thing: p },
    };
    let con = |id, args: Vec<_>| {
        Pattern::ConP(Box::new(pat::ConP {
            info: ConPatInfo::default(),
            name: AmbiguousQName::ambiguous(
                List1::from_vec(vec![a_qname("c", id), a_qname("c'", id + 1)]).unwrap(),
            ),
            args: args.into_boxed_slice(),
        }))
    };
    let named = Arg {
        info: default_arg_info(),
        thing: Named {
            name: Some(WithOrigin {
                origin: Origin::UserWritten,
                thing: Ranged { range: Range::None, thing: intern("n") },
            }),
            thing: var("y", 3),
        },
    };
    let rec = Pattern::RecP(Box::new(pat::RecP {
        kw: kw_range(&Range::None),
        info: ConPatInfo::default(),
        fields: Box::new([
            FieldAssignment { name: cname("f"), expr: Pattern::WildP(Box::new(PatInfo::default())) },
            FieldAssignment {
                name: cname("g"),
                expr: Pattern::LitP(Box::new(pat::LitP {
                    info: PatInfo::default(),
                    literal: Literal::LitNat(5.into()),
                })),
            },
        ]),
    }));
    let pattern = con(
        20,
        vec![
            arg(var("x", 2)),
            named,
            arg(con(30, vec![arg(rec), arg(Pattern::AbsurdP(Box::new(PatInfo::default())))])),
            arg(Pattern::AsP(Box::new(pat::AsP {
                info: PatInfo::default(),
                name: BindName(a_name("z", 4)),
                pattern: Pattern::WithP(Box::new(pat::WithP {
                    info: PatInfo::default(),
                    pattern: Pattern::ProjP(Box::new(pat::ProjP {
                        info: PatInfo::default(),
                        origin: ProjOrigin::ProjPostfix,
                        name: AmbiguousQName::unambiguous(a_qname("p", 40)),
                    })),
                })),
            }))),
            arg(Pattern::DefP(Box::new(pat::DefP {
                info: PatInfo::default(),
                name: AmbiguousQName::unambiguous(a_qname("d", 50)),
                args: Box::new([]),
            }))),
            arg(Pattern::PatternSynP(Box::new(pat::PatternSynP {
                info: PatInfo::default(),
                name: AmbiguousQName::unambiguous(a_qname("s", 60)),
                args: Box::new([arg(var("w", 5))]),
            }))),
        ],
    );
    let defn = PatternSynDefn {
        params: Box::new([
            WithHiding { hiding: Hiding::NotHidden, thing: a_name("x", 2) },
            WithHiding { hiding: Hiding::Hidden, thing: a_name("y", 3) },
        ]),
        pattern,
    };
    let payload = scope::ScopePayload {
        name: a_module(),
        modules: Vec::new(),
        user_warnings: Vec::new(),
        import_warning: None,
        untyped_builtins: Vec::new(),
        pattern_syns: vec![(a_qname("syn", 70), defn.clone())],
    };
    let back = scope::decode(&scope::encode(&payload).unwrap()).unwrap();
    assert_eq!(back.pattern_syns.len(), 1);
    assert_eq!(back.pattern_syns[0].0, a_qname("syn", 70));
    // `Debug` as well as `==`: `Name`'s equality is its id alone.
    assert_eq!(format!("{:?}", back.pattern_syns[0]), format!("{:?}", payload.pattern_syns[0]));
    assert_eq!(back.pattern_syns[0].1, defn);
}
