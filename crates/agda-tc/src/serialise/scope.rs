//! The `SCOPE` section: what an importing module's *scope checker* needs from
//! an interface.
//!
//! Upstream this is `iScope` (`Agda.TypeChecking.Monad.Base`, the
//! `ScopeInfo` of the module's top level) together with the parts of
//! `Interface` that `mergeInterface` and `scopeCheckImport` read before a
//! single declaration of the importer is checked: `iUserWarnings`,
//! `iImportWarning` and the untyped half of `iBuiltin`.  This port's
//! `agda_syntax::scope::monad::ImportedScope` is exactly that record, so this
//! section is that record minus what the importer can rebuild from the
//! imported module's own imports.
//!
//! # What is stored, and what is rebuilt
//!
//! An `ImportedScope` for `M` carries the `Scope` of every module `M`'s scope
//! check knew about, its imports' included, because the importer's
//! `ScopeInfo::modules` must hold them all.  Writing the imports' scopes into
//! `M`'s image would make every image carry its whole cone, so only `M`'s
//! **own** modules are written ([`ScopePayload::modules`]); the reader takes
//! the rest from the `ImportedScope`s of `M`'s direct imports, which it has
//! already loaded in order to check that they are the images `M` was checked
//! against.  The writer refuses (see `agda-cli`'s `imports.rs`) whenever that
//! split would not reproduce `M`'s own record exactly.
//!
//! The three small maps are written whole, imports' entries included: they
//! are a handful of entries, and storing them whole means the reader does not
//! have to reproduce `merge_untyped_builtins`' and `entry().or_insert`'s
//! precedence to get them right.
//!
//! # Ranges are kept
//!
//! The rest of the image drops every range, as upstream's `EmbPrj Range`
//! does for terms.  Upstream keeps them for names (`SerialisedRange`), and so
//! does this section: a binding site is what an `AmbiguousName` or a
//! `ShadowsConstructor` warning prints, and a warm run that printed less than
//! a cold one would be a different answer.  A range names its file by path,
//! re-registered on the way in.
//!
//! # How it fails
//!
//! Every tag, index and length is checked; nothing recurses on user-sized
//! data (`WhyInScope` and concrete qualified names are written as lists).

use super::bytes::{Reader, Writer};
use super::graph::{con_origin_code, con_origin_of};
use super::tables::{
    assoc_code, assoc_of, dec_arg_info, dec_hiding, enc_arg_info, enc_hiding, in_scope_code,
    in_scope_of, origin_code, origin_of, proj_origin_code, proj_origin_of,
};
use super::{Error, Result};
use agda_syntax::abstract_syntax::name::{
    AbstractModule, AbstractName, KindOfName, ModuleName, Name, NameMetadata, QName, WhyInScope,
};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{
    Arg, BoundVariablePosition, IsInstance, Named, Notation, NotationPart, Ranged, WithOrigin,
};
use agda_syntax::concrete::name::{Name as CName, NamePart, QName as CQName};
use agda_syntax::fixity::{Fixity, FixityLevel, Fixity_};
use agda_syntax::position::{Interval, Position, Range, RangeFile, SrcFile};
use agda_syntax::scope::base::{
    DataOrRecordModule, InScopeSet, ModulesInScope, NameSpace, NamesInScope, Scope,
};
use agda_syntax::top_level_module_name::ModuleNameHash;
use agda_syntax::abstract_syntax::name::{AmbQNameEntry, AmbiguousQName};
use agda_syntax::abstract_syntax::{pat, BindName, Pattern, PatternSynDefn, Void};
use agda_syntax::common::{kw_range, ArgInfo, NamedArg, NamedName, WithHiding};
use agda_syntax::concrete::FieldAssignment;
use agda_syntax::info::{ConPatInfo, ConPatLazy, PatInfo};
use agda_syntax::literal::Literal;
use agda_utils::{List1, Symbol};
use std::collections::HashMap;

/// The import surface of one module.  See the module documentation.
#[derive(Clone, Debug)]
pub struct ScopePayload {
    /// `ImportedScope::name`.
    pub name: ModuleName,
    /// The module's **own** modules' scopes, in `ScopeInfo::modules` order.
    pub modules: Vec<(ModuleName, Scope)>,
    /// `ImportedScope::user_warnings`, whole.
    pub user_warnings: Vec<(QName, Box<str>)>,
    /// `ImportedScope::import_warning`.
    pub import_warning: Option<Box<str>>,
    /// `ImportedScope::untyped_builtins`, whole.
    pub untyped_builtins: Vec<(BuiltinId, QName)>,
    /// `iPatternSyns`: the module's **own** pattern synonyms (`stPatternSyns`
    /// as `buildInterface` reads it, `Interaction/Imports.hs:1659`), in key
    /// order.  The imports' are rebuilt from their own images, as the modules
    /// are.  Ranges are kept, unlike upstream's `killRange`: the scope check
    /// of an import here hands its importer the definitions *with* their
    /// ranges, and a warm run must see what a cold one sees.
    pub pattern_syns: Vec<(QName, PatternSynDefn)>,
}

/* -------------------------------------------------------------------------- */
/* Encoding                                                                   */
/* -------------------------------------------------------------------------- */

#[derive(Default)]
struct Enc {
    strings: Vec<String>,
    string_ix: HashMap<String, u32>,
    files: Vec<SrcFile>,
    file_ix: HashMap<SrcFile, u32>,
    modules: Writer,
    n_modules: u32,
    module_ix: HashMap<*const Name, u32>,
    // The table proper is keyed by a module name's *encoding*: two equal
    // names at different addresses are one entry.  Keyed by address alone,
    // which reference shared an entry with which depended on how the scope
    // checker happened to share its allocations, and the same module's image
    // came out different from one importing run to the next.  An image's
    // identity is a hash over it (`super::image_id`), so every such run had
    // its own image of the module.
    module_bytes: HashMap<Vec<u8>, u32>,
    // Keeps every interned `ModuleName` alive for as long as its pointer is a
    // key above, so an address cannot be reused by a different module.
    module_keep: Vec<ModuleName>,
}

impl Enc {
    fn str(&mut self, w: &mut Writer, s: &str) {
        let i = match self.string_ix.get(s) {
            Some(&i) => i,
            None => {
                let i = self.strings.len() as u32;
                self.strings.push(s.to_owned());
                self.string_ix.insert(s.to_owned(), i);
                i
            }
        };
        w.uvar(u64::from(i));
    }

    fn sym(&mut self, w: &mut Writer, s: Symbol) {
        self.str(w, s.as_str());
    }

    fn file(&mut self, w: &mut Writer, f: SrcFile) {
        if f.is_none() {
            w.uvar(0);
            return;
        }
        let i = match self.file_ix.get(&f) {
            Some(&i) => i,
            None => {
                self.files.push(f);
                let i = self.files.len() as u32;
                self.file_ix.insert(f, i);
                i
            }
        };
        w.uvar(u64::from(i));
    }

    fn range(&mut self, w: &mut Writer, r: &Range) {
        let ivs = r.intervals();
        w.uvar(ivs.len() as u64);
        if ivs.is_empty() {
            return;
        }
        self.file(w, r.file());
        for iv in ivs {
            for p in [iv.start, iv.end] {
                w.uvar(u64::from(p.pos));
                w.uvar(u64::from(p.line));
                w.uvar(u64::from(p.col));
            }
        }
    }

    fn cname(&mut self, w: &mut Writer, n: &CName) {
        match n {
            CName::NoName { range, id } => {
                w.u8(0);
                self.range(w, range);
                w.uvar(id.0);
                w.uvar(id.1 .0);
            }
            CName::Name {
                range,
                in_scope,
                parts,
            } => {
                w.u8(1);
                self.range(w, range);
                w.u8(in_scope_code(*in_scope));
                let ps = parts.as_slice();
                w.uvar(ps.len() as u64);
                for p in ps {
                    match p {
                        NamePart::Hole => w.u8(0),
                        NamePart::Id(s) => {
                            w.u8(1);
                            self.sym(w, *s);
                        }
                    }
                }
            }
        }
    }

    fn cqname(&mut self, w: &mut Writer, q: &CQName) {
        // `Qual a (Qual b (QName c))` as the list `[a, b, c]`.
        let mut parts: Vec<&CName> = Vec::new();
        let mut cur = q;
        loop {
            match cur {
                CQName::Qual(n, rest) => {
                    parts.push(n);
                    cur = rest;
                }
                CQName::QName(n) => {
                    parts.push(n);
                    break;
                }
            }
        }
        w.uvar(parts.len() as u64);
        for n in parts {
            self.cname(w, n);
        }
    }

    fn bvp(&mut self, w: &mut Writer, b: &Ranged<BoundVariablePosition>) {
        self.range(w, &b.range);
        w.uvar(b.thing.hole_number as u64);
        w.uvar(b.thing.var_number as u64);
    }

    fn notation(&mut self, w: &mut Writer, n: &Notation) {
        w.uvar(n.len() as u64);
        for p in n {
            match p {
                NotationPart::VarPart { range, position } => {
                    w.u8(0);
                    self.range(w, range);
                    self.bvp(w, position);
                }
                NotationPart::HolePart { range, hole } => {
                    w.u8(1);
                    self.range(w, range);
                    enc_arg_info(w, &hole.info);
                    match &hole.thing.name {
                        None => w.bool(false),
                        Some(nm) => {
                            w.bool(true);
                            w.u8(origin_code(nm.origin));
                            self.range(w, &nm.thing.range);
                            self.sym(w, nm.thing.thing);
                        }
                    }
                    self.range(w, &hole.thing.thing.range);
                    w.uvar(hole.thing.thing.thing as u64);
                }
                NotationPart::WildPart(position) => {
                    w.u8(2);
                    self.bvp(w, position);
                }
                NotationPart::IdPart(s) => {
                    w.u8(3);
                    self.range(w, &s.range);
                    self.sym(w, s.thing);
                }
            }
        }
    }

    fn fixity(&mut self, w: &mut Writer, f: &Fixity_) {
        self.range(w, &f.fixity.range);
        match f.fixity.level {
            FixityLevel::Unrelated => w.u8(0),
            FixityLevel::Related(d) => {
                w.u8(1);
                w.u64(d.0.to_bits());
            }
        }
        w.u8(assoc_code(f.fixity.assoc));
        self.notation(w, &f.notation);
        self.range(w, &f.name_range);
    }

    fn name(&mut self, w: &mut Writer, n: &Name) {
        w.uvar(n.id.0);
        w.uvar(n.id.1 .0);
        self.cname(w, &n.concrete);
        self.cname(w, &n.canonical);
        self.range(w, &n.binding_site);
        self.fixity(w, &n.fixity);
        w.bool(n.is_record_name);
    }

    /// A module name, by its index in the module table.  Looked up by the
    /// address of its shared name list first (so the image is not quadratic
    /// in module depth), then by its encoding, which is what the table is
    /// keyed by: the image is a function of the scope's value.
    fn module(&mut self, w: &mut Writer, m: &ModuleName) {
        let key = m.to_list().as_ptr();
        let i = match self.module_ix.get(&key) {
            Some(&i) => i,
            None => {
                let mut mw = Writer::new();
                let ns = m.to_list();
                mw.uvar(ns.len() as u64);
                for n in ns {
                    self.name(&mut mw, n);
                }
                let i = match self.module_bytes.get(mw.as_slice()) {
                    Some(&i) => i,
                    None => {
                        let i = self.n_modules;
                        self.n_modules += 1;
                        self.modules.raw(mw.as_slice());
                        self.module_bytes.insert(mw.into_vec(), i);
                        i
                    }
                };
                self.module_ix.insert(key, i);
                self.module_keep.push(m.clone());
                i
            }
        };
        w.uvar(u64::from(i));
    }

    fn qname(&mut self, w: &mut Writer, q: &QName) {
        self.module(w, &q.module_name);
        self.name(w, &q.name);
    }

    fn why(&mut self, w: &mut Writer, l: &WhyInScope) {
        let mut steps: Vec<(u8, &CQName)> = Vec::new();
        let mut cur = l;
        loop {
            match cur {
                WhyInScope::Defined => break,
                WhyInScope::Opened(q, rest) => {
                    steps.push((0, q));
                    cur = rest;
                }
                WhyInScope::Applied(q, rest) => {
                    steps.push((1, q));
                    cur = rest;
                }
            }
        }
        w.uvar(steps.len() as u64);
        for (t, q) in steps {
            w.u8(t);
            self.cqname(w, q);
        }
    }

    fn abstract_name(&mut self, w: &mut Writer, a: &AbstractName) {
        self.qname(w, &a.name);
        w.u8(a.kind as u8);
        self.why(w, &a.lineage);
        w.uvar(a.metadata.generalized_vars.len() as u64);
        for (q, n) in &a.metadata.generalized_vars {
            self.qname(w, q);
            self.name(w, n);
        }
        match &a.metadata.is_instance {
            IsInstance::NotInstanceDef => w.u8(0),
            IsInstance::InstanceDef(k) => {
                w.u8(1);
                self.range(w, k.the_kw_range());
            }
        }
    }

    fn names(&mut self, w: &mut Writer, m: &NamesInScope) {
        w.uvar(m.len() as u64);
        for (c, xs) in m {
            self.cname(w, c);
            w.uvar(xs.as_slice().len() as u64);
            for x in xs.as_slice() {
                self.abstract_name(w, x);
            }
        }
    }

    fn name_space(&mut self, w: &mut Writer, ns: &NameSpace) {
        self.names(w, &ns.names);
        w.uvar(ns.name_parts.len() as u64);
        // In upstream's key order (`RawName`, alphabetical).  The map's own is
        // symbol-creation order (see `NamePartsInScope`), which depends on
        // everything the run interned before this module, and the image must
        // not: its identity is a hash over it.
        let mut parts: Vec<_> = ns.name_parts.iter().collect();
        parts.sort_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()));
        for (s, m) in parts {
            self.sym(w, *s);
            self.names(w, m);
        }
        w.uvar(ns.modules.len() as u64);
        for (c, xs) in &ns.modules {
            self.cname(w, c);
            w.uvar(xs.as_slice().len() as u64);
            for x in xs.as_slice() {
                self.module(w, &x.name);
                self.why(w, &x.lineage);
            }
        }
        w.uvar(ns.in_scope.len() as u64);
        for q in &ns.in_scope {
            self.qname(w, q);
        }
    }

    fn scope(&mut self, w: &mut Writer, s: &Scope) {
        self.module(w, &s.name);
        w.uvar(s.parents.len() as u64);
        for p in &s.parents {
            self.module(w, p);
        }
        for ns in &s.name_spaces {
            self.name_space(w, ns);
        }
        w.uvar(s.imports.len() as u64);
        for (c, m) in &s.imports {
            self.cqname(w, c);
            self.module(w, m);
        }
        w.u8(match s.datatype_module {
            None => 0,
            Some(DataOrRecordModule::IsDataModule) => 1,
            Some(DataOrRecordModule::IsRecordModule) => 2,
        });
    }

    /* ---------------------------------------------------------------------- */
    /* Pattern synonyms: `instance EmbPrj (A.Pattern' a)`                     */
    /* (`TypeChecking/Serialise/Instances/Abstract.hs:164`), with its tags.    */
    /* ---------------------------------------------------------------------- */

    fn named_name(&mut self, w: &mut Writer, n: &Option<NamedName>) {
        match n {
            None => w.bool(false),
            Some(nm) => {
                w.bool(true);
                w.u8(origin_code(nm.origin));
                self.range(w, &nm.thing.range);
                self.sym(w, nm.thing.thing);
            }
        }
    }

    fn amb_qname(&mut self, w: &mut Writer, q: &AmbiguousQName) {
        let es = q.entries().as_slice();
        w.uvar(es.len() as u64);
        for e in es {
            match e {
                AmbQNameEntry::AmbQName(x) => {
                    w.u8(0);
                    self.qname(w, x);
                }
                AmbQNameEntry::AmbAbstractName(x) => {
                    w.u8(1);
                    self.abstract_name(w, x);
                }
            }
        }
    }

    /// `instance EmbPrj ConPatInfo` (`Abstract.hs:156`), plus the range.
    fn con_pat_info(&mut self, w: &mut Writer, i: &ConPatInfo) {
        w.u8(con_origin_code(i.origin));
        self.range(w, &i.info.0);
        w.u8(match i.lazy {
            ConPatLazy::ConPatLazy => 0,
            ConPatLazy::ConPatEager => 1,
        });
    }

    /// `tables::enc_literal`'s layout, but with a quoted name written through
    /// this section's own name table.
    fn literal(&mut self, w: &mut Writer, l: &Literal) -> Result<()> {
        match l {
            Literal::LitNat(n) => {
                w.u8(0);
                let (sign, mag) = n.to_bytes_le();
                w.u8(match sign {
                    num_bigint::Sign::Minus => 0,
                    num_bigint::Sign::NoSign => 1,
                    num_bigint::Sign::Plus => 2,
                });
                w.bytes(&mag);
            }
            Literal::LitWord64(x) => {
                w.u8(1);
                w.u64(*x);
            }
            Literal::LitFloat(x) => {
                w.u8(2);
                w.u64(x.to_bits());
            }
            Literal::LitString(s) => {
                w.u8(3);
                w.str(s);
            }
            Literal::LitChar(c) => {
                w.u8(4);
                w.uvar(u64::from(*c));
            }
            Literal::LitQName(q) => {
                w.u8(5);
                self.qname(w, q);
            }
            Literal::LitMeta(_) => {
                return Err(Error::Unsupported {
                    what: "a LitMeta literal in a pattern synonym",
                })
            }
        }
        Ok(())
    }

    /// One pattern, pre-order, off an explicit work list: a node's header,
    /// then for each child its header (`NamedArg` or field name) followed by
    /// the child itself.
    fn pattern(&mut self, w: &mut Writer, p: &Pattern<Void>) -> Result<()> {
        enum Work<'a> {
            Pat(&'a Pattern<Void>),
            Arg(&'a NamedArg<Pattern<Void>>),
            Field(&'a FieldAssignment<Pattern<Void>>),
        }
        let mut todo = vec![Work::Pat(p)];
        while let Some(it) = todo.pop() {
            let p = match it {
                Work::Arg(a) => {
                    enc_arg_info(w, &a.info);
                    self.named_name(w, &a.thing.name);
                    todo.push(Work::Pat(&a.thing.thing));
                    continue;
                }
                Work::Field(f) => {
                    self.cname(w, &f.name);
                    todo.push(Work::Pat(&f.expr));
                    continue;
                }
                Work::Pat(p) => p,
            };
            match p {
                Pattern::VarP(x) => {
                    w.u8(0);
                    self.name(w, &x.0);
                }
                Pattern::ConP(c) => {
                    w.u8(1);
                    self.con_pat_info(w, &c.info);
                    self.amb_qname(w, &c.name);
                    w.uvar(c.args.len() as u64);
                    todo.extend(c.args.iter().rev().map(Work::Arg));
                }
                Pattern::DefP(c) => {
                    w.u8(2);
                    self.range(w, &c.info.0);
                    self.amb_qname(w, &c.name);
                    w.uvar(c.args.len() as u64);
                    todo.extend(c.args.iter().rev().map(Work::Arg));
                }
                Pattern::WildP(i) => {
                    w.u8(3);
                    self.range(w, &i.0);
                }
                Pattern::AsP(a) => {
                    w.u8(4);
                    self.range(w, &a.info.0);
                    self.name(w, &a.name.0);
                    todo.push(Work::Pat(&a.pattern));
                }
                Pattern::DotP(d) => match d.expr {},
                Pattern::AbsurdP(i) => {
                    w.u8(6);
                    self.range(w, &i.0);
                }
                Pattern::LitP(l) => {
                    w.u8(7);
                    self.range(w, &l.info.0);
                    self.literal(w, &l.literal)?;
                }
                Pattern::ProjP(x) => {
                    w.u8(8);
                    self.range(w, &x.info.0);
                    w.u8(proj_origin_code(x.origin));
                    self.amb_qname(w, &x.name);
                }
                Pattern::PatternSynP(c) => {
                    w.u8(9);
                    self.range(w, &c.info.0);
                    self.amb_qname(w, &c.name);
                    w.uvar(c.args.len() as u64);
                    todo.extend(c.args.iter().rev().map(Work::Arg));
                }
                Pattern::RecP(rp) => {
                    w.u8(10);
                    self.range(w, rp.kw.the_kw_range());
                    self.con_pat_info(w, &rp.info);
                    w.uvar(rp.fields.len() as u64);
                    todo.extend(rp.fields.iter().rev().map(Work::Field));
                }
                Pattern::EqualP(e) => match e.equations.head().0 {},
                Pattern::WithP(x) => {
                    w.u8(11);
                    self.range(w, &x.info.0);
                    todo.push(Work::Pat(&x.pattern));
                }
            }
        }
        Ok(())
    }

    /// `instance EmbPrj A.PatternSynDefn` (`Abstract.hs:206`).
    fn pattern_syn(&mut self, w: &mut Writer, d: &PatternSynDefn) -> Result<()> {
        w.uvar(d.params.len() as u64);
        for p in d.params.iter() {
            enc_hiding(w, &p.hiding);
            self.name(w, &p.thing);
        }
        self.pattern(w, &d.pattern)
    }
}

/// Encode a payload as the `SCOPE` section's body.
///
/// Infallible today; `Result` so that a field this format cannot represent
/// can be refused at encode time, as every other section's encoder does.
pub fn encode(p: &ScopePayload) -> Result<Vec<u8>> {
    let mut e = Enc::default();
    let mut body = Writer::new();
    e.module(&mut body, &p.name);
    body.uvar(p.modules.len() as u64);
    for (m, s) in &p.modules {
        e.module(&mut body, m);
        e.scope(&mut body, s);
    }
    body.uvar(p.user_warnings.len() as u64);
    for (q, s) in &p.user_warnings {
        e.qname(&mut body, q);
        body.str(s);
    }
    match &p.import_warning {
        None => body.bool(false),
        Some(s) => {
            body.bool(true);
            body.str(s);
        }
    }
    body.uvar(p.untyped_builtins.len() as u64);
    for (b, q) in &p.untyped_builtins {
        body.str(b.as_str());
        e.qname(&mut body, q);
    }
    body.uvar(p.pattern_syns.len() as u64);
    for (q, d) in &p.pattern_syns {
        e.qname(&mut body, q);
        e.pattern_syn(&mut body, d)?;
    }

    // The files, which may still add strings.
    let mut files = Writer::new();
    files.uvar(e.files.len() as u64);
    for f in e.files.clone() {
        let rf = f.get().ok_or(Error::Unsupported {
            what: "a range in an unregistered file",
        })?;
        e.str(&mut files, rf.path.as_str());
        match &rf.name {
            None => files.bool(false),
            Some(n) => {
                files.bool(true);
                files.u64(n.id.0);
                e.str(&mut files, &n.to_dotted_string());
                files.bool(n.inferred);
            }
        }
    }

    let mut out = Writer::new();
    out.uvar(e.strings.len() as u64);
    for s in &e.strings {
        out.str(s);
    }
    let mut v = out.into_vec();
    v.extend_from_slice(&files.into_vec());
    let mut mw = Writer::new();
    mw.uvar(u64::from(e.n_modules));
    let mut v2 = mw.into_vec();
    v2.extend_from_slice(&std::mem::take(&mut e.modules).into_vec());
    v.extend_from_slice(&v2);
    v.extend_from_slice(&body.into_vec());
    Ok(v)
}

/* -------------------------------------------------------------------------- */
/* Decoding                                                                   */
/* -------------------------------------------------------------------------- */

struct Dec {
    syms: Vec<Symbol>,
    strs: Vec<String>,
    files: Vec<SrcFile>,
    modules: Vec<ModuleName>,
}

fn usize_of(v: u64) -> Result<usize> {
    usize::try_from(v).map_err(|_| Error::TooLarge)
}

impl Dec {
    fn sym(&self, r: &mut Reader<'_>) -> Result<Symbol> {
        let i = r.uvar32()?;
        self.syms
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "scope string", i })
    }

    fn string(&self, r: &mut Reader<'_>) -> Result<&str> {
        let i = r.uvar32()?;
        self.strs
            .get(i as usize)
            .map(String::as_str)
            .ok_or(Error::BadIndex { what: "scope string", i })
    }

    fn range(&self, r: &mut Reader<'_>) -> Result<Range> {
        let n = r.seq_len()?;
        if n == 0 {
            return Ok(Range::None);
        }
        let fi = r.uvar32()?;
        let file = if fi == 0 {
            SrcFile::NONE
        } else {
            *self
                .files
                .get(fi as usize - 1)
                .ok_or(Error::BadIndex { what: "scope file", i: fi })?
        };
        let mut ivs = Vec::new();
        ivs.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let mut ps = [Position::START; 2];
            for p in &mut ps {
                *p = Position::new(r.uvar32()?, r.uvar32()?, r.uvar32()?);
            }
            ivs.push(Interval::new(ps[0], ps[1]));
        }
        Ok(Range::from_intervals(file, ivs))
    }

    fn cname(&self, r: &mut Reader<'_>) -> Result<CName> {
        Ok(match r.u8()? {
            0 => {
                let range = self.range(r)?;
                let a = r.uvar()?;
                let b = r.uvar()?;
                CName::NoName {
                    range,
                    id: agda_syntax::common::NameId(a, ModuleNameHash(b)),
                }
            }
            1 => {
                let range = self.range(r)?;
                let in_scope = in_scope_of(r.u8()?)?;
                let n = r.seq_len()?;
                let mut parts = Vec::new();
                parts.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
                for _ in 0..n {
                    parts.push(match r.u8()? {
                        0 => NamePart::Hole,
                        1 => NamePart::Id(self.sym(r)?),
                        t => {
                            return Err(Error::BadTag {
                                what: "NamePart",
                                tag: u32::from(t),
                            })
                        }
                    });
                }
                CName::Name {
                    range,
                    in_scope,
                    parts: List1::from_vec(parts).ok_or(Error::Empty { what: "NameParts" })?.into(),
                }
            }
            t => {
                return Err(Error::BadTag {
                    what: "concrete::Name",
                    tag: u32::from(t),
                })
            }
        })
    }

    fn cqname(&self, r: &mut Reader<'_>) -> Result<CQName> {
        let n = r.seq_len()?;
        let mut parts = Vec::new();
        parts.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            parts.push(self.cname(r)?);
        }
        let mut it = parts.into_iter().rev();
        let last = it.next().ok_or(Error::Empty { what: "concrete QName" })?;
        let mut q = CQName::QName(last);
        for n in it {
            q = CQName::Qual(n, std::sync::Arc::new(q));
        }
        Ok(q)
    }

    fn bvp(&self, r: &mut Reader<'_>) -> Result<Ranged<BoundVariablePosition>> {
        let range = self.range(r)?;
        let h = usize_of(r.uvar()?)?;
        let v = usize_of(r.uvar()?)?;
        Ok(Ranged {
            range,
            thing: BoundVariablePosition::new(h, v),
        })
    }

    fn notation(&self, r: &mut Reader<'_>) -> Result<Notation> {
        let n = r.seq_len()?;
        let mut out = Vec::new();
        out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            out.push(match r.u8()? {
                0 => {
                    let range = self.range(r)?;
                    let position = self.bvp(r)?;
                    NotationPart::VarPart { range, position }
                }
                1 => {
                    let range = self.range(r)?;
                    let info = dec_arg_info(r)?;
                    let name = if r.bool()? {
                        let origin = origin_of(r.u8()?)?;
                        let nr = self.range(r)?;
                        let s = self.sym(r)?;
                        Some(WithOrigin {
                            origin,
                            thing: Ranged { range: nr, thing: s },
                        })
                    } else {
                        None
                    };
                    let hr = self.range(r)?;
                    let k = usize_of(r.uvar()?)?;
                    NotationPart::HolePart {
                        range,
                        hole: Arg {
                            info,
                            thing: Named {
                                name,
                                thing: Ranged { range: hr, thing: k },
                            },
                        },
                    }
                }
                2 => NotationPart::WildPart(self.bvp(r)?),
                3 => {
                    let range = self.range(r)?;
                    NotationPart::IdPart(Ranged {
                        range,
                        thing: self.sym(r)?,
                    })
                }
                t => {
                    return Err(Error::BadTag {
                        what: "NotationPart",
                        tag: u32::from(t),
                    })
                }
            });
        }
        Ok(out)
    }

    fn fixity(&self, r: &mut Reader<'_>) -> Result<Fixity_> {
        let range = self.range(r)?;
        let level = match r.u8()? {
            0 => FixityLevel::Unrelated,
            1 => FixityLevel::Related(agda_syntax::fixity::PrecedenceLevel(f64::from_bits(
                r.u64()?,
            ))),
            t => {
                return Err(Error::BadTag {
                    what: "FixityLevel",
                    tag: u32::from(t),
                })
            }
        };
        let assoc = assoc_of(r.u8()?)?;
        let notation = self.notation(r)?;
        let name_range = self.range(r)?;
        Ok(Fixity_ {
            fixity: Fixity {
                range,
                level,
                assoc,
            },
            notation,
            name_range,
        })
    }

    fn name(&self, r: &mut Reader<'_>) -> Result<Name> {
        let a = r.uvar()?;
        let b = r.uvar()?;
        let concrete = self.cname(r)?;
        let canonical = self.cname(r)?;
        let binding_site = self.range(r)?;
        let fixity = self.fixity(r)?;
        let is_record_name = r.bool()?;
        Ok(Name::from(agda_syntax::abstract_syntax::name::NameData {
            id: agda_syntax::common::NameId(a, ModuleNameHash(b)),
            concrete,
            canonical,
            binding_site,
            fixity,
            is_record_name,
        }))
    }

    fn module(&self, r: &mut Reader<'_>) -> Result<ModuleName> {
        let i = r.uvar32()?;
        self.modules
            .get(i as usize)
            .cloned()
            .ok_or(Error::BadIndex { what: "scope module", i })
    }

    fn qname(&self, r: &mut Reader<'_>) -> Result<QName> {
        let m = self.module(r)?;
        let n = self.name(r)?;
        Ok(QName::new(m, n))
    }

    fn why(&self, r: &mut Reader<'_>) -> Result<WhyInScope> {
        let n = r.seq_len()?;
        let mut steps = Vec::new();
        steps.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let t = r.u8()?;
            let q = self.cqname(r)?;
            steps.push((t, q));
        }
        let mut w = WhyInScope::Defined;
        for (t, q) in steps.into_iter().rev() {
            w = match t {
                0 => WhyInScope::Opened(q, std::rc::Rc::new(w)),
                1 => WhyInScope::Applied(q, std::rc::Rc::new(w)),
                t => {
                    return Err(Error::BadTag {
                        what: "WhyInScope",
                        tag: u32::from(t),
                    })
                }
            };
        }
        Ok(w)
    }

    fn abstract_name(&self, r: &mut Reader<'_>) -> Result<AbstractName> {
        let name = self.qname(r)?;
        let k = r.u8()?;
        let kind = *KindOfName::ALL.get(k as usize).ok_or(Error::BadTag {
            what: "KindOfName",
            tag: u32::from(k),
        })?;
        if kind as u8 != k {
            return Err(Error::BadTag {
                what: "KindOfName",
                tag: u32::from(k),
            });
        }
        let lineage = self.why(r)?;
        let n = r.seq_len()?;
        let mut generalized_vars = std::collections::BTreeMap::new();
        for _ in 0..n {
            let q = self.qname(r)?;
            let x = self.name(r)?;
            generalized_vars.insert(q, x);
        }
        let is_instance = match r.u8()? {
            0 => IsInstance::NotInstanceDef,
            1 => IsInstance::InstanceDef(agda_syntax::common::kw_range(&self.range(r)?)),
            t => {
                return Err(Error::BadTag {
                    what: "IsInstance",
                    tag: u32::from(t),
                })
            }
        };
        Ok(AbstractName {
            name,
            kind,
            lineage,
            metadata: NameMetadata {
                generalized_vars,
                is_instance,
            },
        })
    }

    fn names(&self, r: &mut Reader<'_>) -> Result<NamesInScope> {
        let n = r.seq_len()?;
        let mut v = Vec::new();
        v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let c = self.cname(r)?;
            let k = r.seq_len()?;
            let mut xs = Vec::new();
            xs.try_reserve(k).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..k {
                xs.push(self.abstract_name(r)?);
            }
            v.push((c, List1::from_vec(xs).ok_or(Error::Empty { what: "names in scope" })?));
        }
        Ok(v.into_iter().collect())
    }

    fn name_space(&self, r: &mut Reader<'_>) -> Result<NameSpace> {
        let names = self.names(r)?;
        let n = r.seq_len()?;
        let mut parts = Vec::new();
        parts.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let s = self.sym(r)?;
            parts.push((s, self.names(r)?));
        }
        let n = r.seq_len()?;
        let mut mods = Vec::new();
        mods.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let c = self.cname(r)?;
            let k = r.seq_len()?;
            let mut xs = Vec::new();
            xs.try_reserve(k).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..k {
                let name = self.module(r)?;
                let lineage = self.why(r)?;
                xs.push(AbstractModule { name, lineage });
            }
            mods.push((c, List1::from_vec(xs).ok_or(Error::Empty { what: "modules in scope" })?));
        }
        let n = r.seq_len()?;
        let mut in_scope = Vec::new();
        in_scope.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            in_scope.push(std::rc::Rc::new(self.qname(r)?));
        }
        let modules: ModulesInScope = mods.into_iter().collect();
        let in_scope: InScopeSet = in_scope.into_iter().collect();
        Ok(NameSpace {
            names,
            name_parts: parts.into_iter().collect(),
            modules,
            in_scope,
        })
    }

    fn scope(&self, r: &mut Reader<'_>) -> Result<Scope> {
        let name = self.module(r)?;
        let n = r.seq_len()?;
        let mut parents = Vec::new();
        parents.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            parents.push(self.module(r)?);
        }
        let name_spaces = [self.name_space(r)?, self.name_space(r)?, self.name_space(r)?];
        let n = r.seq_len()?;
        let mut imports = Vec::new();
        imports.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let c = self.cqname(r)?;
            imports.push((c, self.module(r)?));
        }
        let datatype_module = match r.u8()? {
            0 => None,
            1 => Some(DataOrRecordModule::IsDataModule),
            2 => Some(DataOrRecordModule::IsRecordModule),
            t => {
                return Err(Error::BadTag {
                    what: "DataOrRecordModule",
                    tag: u32::from(t),
                })
            }
        };
        Ok(Scope {
            name,
            parents,
            name_spaces,
            imports: imports.into_iter().collect(),
            datatype_module,
        })
    }

    /* ---------------------------------------------------------------------- */
    /* Pattern synonyms                                                       */
    /* ---------------------------------------------------------------------- */

    fn named_name(&self, r: &mut Reader<'_>) -> Result<Option<NamedName>> {
        if !r.bool()? {
            return Ok(None);
        }
        let origin = origin_of(r.u8()?)?;
        let range = self.range(r)?;
        let thing = self.sym(r)?;
        Ok(Some(WithOrigin {
            origin,
            thing: Ranged { range, thing },
        }))
    }

    fn amb_qname(&self, r: &mut Reader<'_>) -> Result<AmbiguousQName> {
        let n = r.seq_len()?;
        let mut es = Vec::new();
        es.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            es.push(match r.u8()? {
                0 => AmbQNameEntry::AmbQName(self.qname(r)?),
                1 => AmbQNameEntry::AmbAbstractName(self.abstract_name(r)?),
                t => {
                    return Err(Error::BadTag {
                        what: "AmbQNameEntry",
                        tag: u32::from(t),
                    })
                }
            });
        }
        let es = List1::from_vec(es).ok_or(Error::Empty { what: "AmbiguousQName" })?;
        let q = AmbiguousQName::from_entries(es);
        // The writer's list is `Map1`-ordered with no duplicate; a body that
        // is not was not written by `Enc::amb_qname`.
        if q.entries().len() != n || !q.invariant() {
            return Err(Error::Unsupported {
                what: "an AmbiguousQName out of order",
            });
        }
        Ok(q)
    }

    fn con_pat_info(&self, r: &mut Reader<'_>) -> Result<ConPatInfo> {
        let origin = con_origin_of(r.u8()?)?;
        let info = PatInfo(self.range(r)?);
        let lazy = match r.u8()? {
            0 => ConPatLazy::ConPatLazy,
            1 => ConPatLazy::ConPatEager,
            t => {
                return Err(Error::BadTag {
                    what: "ConPatLazy",
                    tag: u32::from(t),
                })
            }
        };
        Ok(ConPatInfo { origin, info, lazy })
    }

    fn literal(&self, r: &mut Reader<'_>) -> Result<Literal> {
        Ok(match r.u8()? {
            0 => {
                let sign = match r.u8()? {
                    0 => num_bigint::Sign::Minus,
                    1 => num_bigint::Sign::NoSign,
                    2 => num_bigint::Sign::Plus,
                    t => {
                        return Err(Error::BadTag {
                            what: "BigInt sign",
                            tag: u32::from(t),
                        })
                    }
                };
                let mag = r.bytes()?;
                Literal::LitNat(num_bigint::BigInt::from_bytes_le(sign, mag))
            }
            1 => Literal::LitWord64(r.u64()?),
            2 => Literal::LitFloat(f64::from_bits(r.u64()?)),
            3 => Literal::LitString(r.str()?.into()),
            4 => Literal::LitChar(r.uvar32()?),
            5 => Literal::LitQName(Box::new(self.qname(r)?)),
            t => {
                return Err(Error::BadTag {
                    what: "Literal",
                    tag: u32::from(t),
                })
            }
        })
    }

    /// The inverse of `Enc::pattern`, off an explicit frame stack.
    fn pattern(&self, r: &mut Reader<'_>) -> Result<Pattern<Void>> {
        enum Head {
            Con(ConPatInfo),
            Def(PatInfo),
            Syn(PatInfo),
        }
        enum Frame {
            Args {
                head: Head,
                name: AmbiguousQName,
                left: usize,
                done: Vec<NamedArg<Pattern<Void>>>,
                hdr: Option<(ArgInfo, Option<NamedName>)>,
            },
            Rec {
                kw: Range,
                info: ConPatInfo,
                left: usize,
                done: Vec<FieldAssignment<Pattern<Void>>>,
                hdr: Option<CName>,
            },
            As {
                info: PatInfo,
                name: BindName,
            },
            With {
                info: PatInfo,
            },
        }
        let build = |head: Head, name: AmbiguousQName, args: Vec<NamedArg<Pattern<Void>>>| {
            let args = args.into_boxed_slice();
            match head {
                Head::Con(info) => Pattern::ConP(Box::new(pat::ConP { info, name, args })),
                Head::Def(info) => Pattern::DefP(Box::new(pat::DefP { info, name, args })),
                Head::Syn(info) => {
                    Pattern::PatternSynP(Box::new(pat::PatternSynP { info, name, args }))
                }
            }
        };
        let mut stack: Vec<Frame> = Vec::new();
        loop {
            // The header of the top frame's next child.
            match stack.last_mut() {
                Some(Frame::Args { hdr, .. }) => {
                    *hdr = Some((dec_arg_info(r)?, self.named_name(r)?));
                }
                Some(Frame::Rec { hdr, .. }) => *hdr = Some(self.cname(r)?),
                Some(Frame::As { .. } | Frame::With { .. }) | None => {}
            }
            let mut done = match r.u8()? {
                0 => Pattern::VarP(Box::new(BindName(self.name(r)?))),
                t @ (1 | 2 | 9) => {
                    let head = match t {
                        1 => Head::Con(self.con_pat_info(r)?),
                        2 => Head::Def(PatInfo(self.range(r)?)),
                        _ => Head::Syn(PatInfo(self.range(r)?)),
                    };
                    let name = self.amb_qname(r)?;
                    let n = r.seq_len()?;
                    if n == 0 {
                        build(head, name, Vec::new())
                    } else {
                        let mut done = Vec::new();
                        done.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
                        stack.push(Frame::Args {
                            head,
                            name,
                            left: n,
                            done,
                            hdr: None,
                        });
                        continue;
                    }
                }
                3 => Pattern::WildP(Box::new(PatInfo(self.range(r)?))),
                4 => {
                    let info = PatInfo(self.range(r)?);
                    let name = BindName(self.name(r)?);
                    stack.push(Frame::As { info, name });
                    continue;
                }
                6 => Pattern::AbsurdP(Box::new(PatInfo(self.range(r)?))),
                7 => {
                    let info = PatInfo(self.range(r)?);
                    let literal = self.literal(r)?;
                    Pattern::LitP(Box::new(pat::LitP { info, literal }))
                }
                8 => {
                    let info = PatInfo(self.range(r)?);
                    let origin = proj_origin_of(r.u8()?)?;
                    let name = self.amb_qname(r)?;
                    Pattern::ProjP(Box::new(pat::ProjP { info, origin, name }))
                }
                10 => {
                    let kw = self.range(r)?;
                    let info = self.con_pat_info(r)?;
                    let n = r.seq_len()?;
                    if n == 0 {
                        Pattern::RecP(Box::new(pat::RecP {
                            kw: kw_range(&kw),
                            info,
                            fields: Box::new([]),
                        }))
                    } else {
                        let mut done = Vec::new();
                        done.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
                        stack.push(Frame::Rec {
                            kw,
                            info,
                            left: n,
                            done,
                            hdr: None,
                        });
                        continue;
                    }
                }
                11 => {
                    let info = PatInfo(self.range(r)?);
                    stack.push(Frame::With { info });
                    continue;
                }
                // 5 (`DotP`) cannot be written: `Pattern<Void>` has none.
                t => {
                    return Err(Error::BadTag {
                        what: "Pattern",
                        tag: u32::from(t),
                    })
                }
            };
            // Hand the finished pattern up, closing every frame it fills.
            loop {
                let Some(f) = stack.pop() else {
                    return Ok(done);
                };
                done = match f {
                    Frame::Args {
                        head,
                        name,
                        left,
                        done: mut ds,
                        hdr,
                    } => {
                        let (info, nm) = hdr.ok_or(Error::Empty { what: "pattern argument" })?;
                        ds.push(Arg {
                            info,
                            thing: Named {
                                name: nm,
                                thing: done,
                            },
                        });
                        if left > 1 {
                            stack.push(Frame::Args {
                                head,
                                name,
                                left: left - 1,
                                done: ds,
                                hdr: None,
                            });
                            break;
                        }
                        build(head, name, ds)
                    }
                    Frame::Rec {
                        kw,
                        info,
                        left,
                        done: mut ds,
                        hdr,
                    } => {
                        let fname = hdr.ok_or(Error::Empty { what: "record pattern field" })?;
                        ds.push(FieldAssignment {
                            name: fname,
                            expr: done,
                        });
                        if left > 1 {
                            stack.push(Frame::Rec {
                                kw,
                                info,
                                left: left - 1,
                                done: ds,
                                hdr: None,
                            });
                            break;
                        }
                        Pattern::RecP(Box::new(pat::RecP {
                            kw: kw_range(&kw),
                            info,
                            fields: ds.into_boxed_slice(),
                        }))
                    }
                    Frame::As { info, name } => Pattern::AsP(Box::new(pat::AsP {
                        info,
                        name,
                        pattern: done,
                    })),
                    Frame::With { info } => {
                        Pattern::WithP(Box::new(pat::WithP { info, pattern: done }))
                    }
                };
            }
        }
    }

    fn pattern_syn(&self, r: &mut Reader<'_>) -> Result<PatternSynDefn> {
        let n = r.seq_len()?;
        let mut params = Vec::new();
        params.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let hiding = dec_hiding(r)?;
            params.push(WithHiding {
                hiding,
                thing: self.name(r)?,
            });
        }
        Ok(PatternSynDefn {
            params: params.into_boxed_slice(),
            pattern: self.pattern(r)?,
        })
    }
}

/// Decode a `SCOPE` section body.
///
/// # Errors
///
/// A truncated or corrupt body, a tag out of range, an index past its table,
/// a file path that is not absolute.
pub fn decode(bs: &[u8]) -> Result<ScopePayload> {
    let mut r = Reader::new(bs, "SCOPE");
    let n = r.seq_len()?;
    let mut strs = Vec::new();
    strs.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    let mut syms = Vec::new();
    syms.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let s = r.str()?;
        syms.push(agda_utils::interner::intern(s));
        strs.push(s.to_owned());
    }
    let mut d = Dec {
        syms,
        strs,
        files: Vec::new(),
        modules: Vec::new(),
    };
    let n = r.seq_len()?;
    for _ in 0..n {
        let path = d.string(&mut r)?.to_owned();
        let path = agda_utils::AbsolutePath::new(std::path::Path::new(&path)).map_err(|_| {
            Error::Unsupported {
                what: "a range whose file path is not absolute",
            }
        })?;
        let name = if r.bool()? {
            let id = r.u64()?;
            let dotted = d.string(&mut r)?.to_owned();
            let inferred = r.bool()?;
            Some(agda_syntax::top_level_module_name::TopLevelModuleName {
                range: (),
                id: ModuleNameHash(id),
                parts: agda_syntax::top_level_module_name::parts_from_dotted(&dotted),
                inferred,
            })
        } else {
            None
        };
        d.files.push(SrcFile::register(RangeFile { path, name }));
    }
    let n = r.seq_len()?;
    d.modules.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let k = r.seq_len()?;
        let mut ns = Vec::new();
        ns.try_reserve(k).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..k {
            ns.push(d.name(&mut r)?);
        }
        d.modules.push(ModuleName::from_list(ns));
    }
    let name = d.module(&mut r)?;
    let n = r.seq_len()?;
    let mut modules = Vec::new();
    modules.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let m = d.module(&mut r)?;
        let s = d.scope(&mut r)?;
        modules.push((m, s));
    }
    let n = r.seq_len()?;
    let mut user_warnings = Vec::new();
    user_warnings.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let q = d.qname(&mut r)?;
        user_warnings.push((q, r.str()?.into()));
    }
    let import_warning = if r.bool()? {
        Some(r.str()?.into())
    } else {
        None
    };
    let n = r.seq_len()?;
    let mut untyped_builtins = Vec::new();
    untyped_builtins.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let b = BuiltinId::by_id(r.str()?).ok_or(Error::Unsupported {
            what: "a BUILTIN name this build does not know",
        })?;
        untyped_builtins.push((b, d.qname(&mut r)?));
    }
    let n = r.seq_len()?;
    let mut pattern_syns = Vec::new();
    pattern_syns.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let q = d.qname(&mut r)?;
        pattern_syns.push((q, d.pattern_syn(&mut r)?));
    }
    r.finish()?;
    Ok(ScopePayload {
        name,
        modules,
        user_warnings,
        import_warning,
        untyped_builtins,
        pattern_syns,
    })
}
