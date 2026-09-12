//! Resolving `import M`: the one service the scope checker cannot provide for
//! itself.
//!
//! `agda_syntax::scope::monad::ImportResolver` is the seam
//! (`agda-syntax` deliberately cannot read files); this is the driver's
//! implementation of it.  Upstream the same job is
//! `Agda.Interaction.Imports.scopeCheckImport` plus
//! `Agda.Interaction.FindFile.findFile`, reached through `TCM`.
//!
//! # What it does
//!
//! `import A.B.C` becomes a search for `A/B/C.agda` (or a literate extension)
//! under each *root*, in order; the first hit is read, parsed and
//! scope-checked with this same resolver, and the scopes it defines are handed
//! back to be merged into the importing file's scope.  Results are cached by
//! module name, so a diamond costs one load, and a cycle is broken rather than
//! recursing.
//!
//! # Roots, and where they come from
//!
//! In `getIncludeDirs` order, which is what decides ties:
//!
//! 1. every `-i`/`--include-path`, made absolute against the working
//!    directory, in the order given — or `.` if none were given, which is
//!    `defaultOptions`' behaviour;
//! 2. `$Agda_datadir/lib/prim`, the primitive library, when `Agda_datadir` is
//!    set.  That environment variable is Agda's own (Cabal's `Paths_Agda`
//!    reads it), and `libToTCM` puts `<datadir>/lib/prim` on the include path
//!    unconditionally — `--no-libraries` does not remove it.  We have no data
//!    directory of our own, so honouring the variable is the whole of our
//!    support for `Agda.Builtin.*`: without it every `Agda.Builtin` import is
//!    unresolved, which is honest but unhelpful.
//! 3. the *root* of the file being checked: its directory with one component
//!    removed per qualifier in its own module name, which is
//!    `Agda.Interaction.FindFile`'s `rootNameModule`.  `test/Succeed/X.agda`
//!    declaring `module X` roots at `test/Succeed`, so a sibling
//!    `Imports/Y.agda` resolves even with no `-i` at all.
//!
//! # Deviations from the Haskell original, all of them visible in the result
//!
//! * **No interface files.**  Upstream reads a `.agdai` when it is newer than
//!   the source; we always re-scope-check the source.  With the cache that is
//!   linear in the transitive closure, but it is work upstream does not do.
//!   The same goes for the *signature*: we keep each load's abstract
//!   declarations (see [`FileImports::take_imported`]) and the caller
//!   re-elaborates them, where upstream would deserialise a `Signature` out of
//!   the `.agdai`.  `agda_driver::interaction::imports` has the reader and the
//!   writer; what it does not have is a way to certify that a module *passed*,
//!   and writing an interface for a module whose check did not complete would
//!   be a wrong accept manufactured on disk.  So the interface stays unused
//!   until `typecheck.rs` grows a success arm, and until then re-checking is
//!   the only honest option.
//! * **No libraries.**  `.agda-lib` files are not read, so a dependency that
//!   is only reachable through a library is not found.  Every upstream test
//!   suite passes `--no-libraries`, so this costs nothing there.
//! * **A failure is not fatal.**  If the file is missing, does not parse, or
//!   does not scope-check, we return `Ok(None)` and the scope checker records
//!   the name in `ScopeM::unresolved_imports` and carries on with an empty
//!   module.  Upstream would abort.  The pipeline turns a name that went
//!   missing *because* of that into an `unimplemented` marker rather than a
//!   diagnostic (see `crate::pipeline::Scoped`), which is what keeps the
//!   difference from being silently absorbed.
//! * **A separate `NameId` space per module.**  Each loaded module gets its
//!   own `ModuleNameHash`, so its names cannot collide with the importer's.
//!   Upstream derives the hash from the top-level module name; ours is a
//!   counter, so the *values* differ from Agda's while the distinctness that
//!   matters here does not.
//! * **Sorts are not shared when there is no `Agda.Primitive` to share.**  A
//!   module scope-checked here synthesises its own `Agda.Primitive` when the
//!   real one is not on the roots, so its `Set` is a different `QName` from
//!   the importer's.  Now that the caller type-checks these declarations
//!   (`crate::typecheck::check_cone`) this is no longer only a scope-level
//!   remark, and it survives for one reason: `agda_tc::rules::term`'s
//!   `is_name_of_univ` recognises a universe by the *shape* of its name — base
//!   name `Set`/`Prop`/`SSet` in a module whose last component is `Primitive`
//!   — rather than by `QName` identity, so every copy is recognised.  When
//!   `Agda.Primitive` *is* on the roots there is one copy, because the load
//!   goes through the same cache as any other import.

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::NameIdSupply;
use agda_syntax::concrete::name::QName as CQName;
use agda_syntax::scope::monad::{
    ImportResolver, ImportedScope, ScopeError, ScopeM, ScopeResult,
};
use agda_syntax::top_level_module_name::boot::ModuleNameHash;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// How deep an import chain may go before we stop.
///
/// Not upstream: there is no such limit in Agda, whose stack grows on the
/// heap.  Ours is a recursion over the real stack, and a corpus sweep should
/// fail a pathological chain rather than the process.  No file in
/// `~/agda/test` comes close.
const MAX_DEPTH: usize = 64;

/// One module this resolver loaded, with the abstract syntax the type checker
/// needs in order to give it a signature.
///
/// Upstream's counterpart is an `Interface`, and its `iSignature` is a
/// *checked* signature read off disk.  This is deliberately weaker: it is the
/// input to a check, not the output of one, and the caller is the one that
/// runs `checkDecls` over it.  The difference is the whole safety argument —
/// nothing here can assert that a module passed, so nothing here can be
/// mistaken for evidence that it did.
pub struct Imported {
    /// The module name as the `import` spelled it, for diagnostics.
    pub name: String,
    /// `TopLevelInfo::decls` from this module's own scope check.
    pub decls: Vec<a::Declaration>,
    /// `hashText` of this module's own source, exactly as read.
    ///
    /// Recorded here rather than recomputed later because this is the only
    /// place that knows *which file* the name resolved to: re-deriving it
    /// would mean re-running [`FileImports::find`] against an include path
    /// that may since have changed, which is the mistake this field exists to
    /// make impossible.  `crate::iface` folds these into the image's
    /// `iFullHash`.
    pub source_hash: u64,
}

/// A resolver that looks modules up on a fixed list of directories.
pub struct FileImports {
    /// Where to look, in `getIncludeDirs` order.  Absolute.
    roots: Vec<PathBuf>,
    /// The modules whose load has been started and not finished: the cycle
    /// guard.  Short, so a `Vec` beats a set.
    loading: Vec<String>,
    /// Every answer so far, `None` for "could not be loaded".  Keyed by the
    /// printed module name, which is what an `import` names it by.
    cache: HashMap<String, Option<ImportedScope>>,
    /// The next `ModuleNameHash`, so that two loaded modules cannot mint the
    /// same `NameId`.  Starts at 1: 0 is `ModuleNameHash::NONE`, which is the
    /// importing file's own.
    next_hash: u64,
    /// Names an `import` asked for that could not be loaded, with the reason.
    /// Reported by `--dump-ast`; `ScopeM` keeps its own list of the names.
    pub failures: Vec<(String, String)>,
    /// Every module that loaded, **in dependency order**: a module is pushed
    /// when its own `load` finishes, and `load` only finishes after the scope
    /// check that triggered its nested loads has returned.  So the list is a
    /// post-order of the import graph, which is the order
    /// `Imports.typeCheckMain` visits the cone in and the order a caller has
    /// to elaborate them in for each module's names to exist before the module
    /// that mentions them.
    ///
    /// One entry per module, not one per `import`: `load` runs once per module
    /// because `resolve_import` consults `cache` first, so a diamond
    /// contributes its shared vertex exactly once and nothing is checked
    /// twice.
    imported: Vec<Imported>,
}

impl FileImports {
    /// The roots for this invocation.  See the module documentation for the
    /// order and where each entry comes from.
    pub fn new(include_paths: &[PathBuf], input: &Path, module_name: &CQName) -> FileImports {
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let absolutise = |p: &Path| -> PathBuf {
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                cwd.join(p)
            }
        };

        let mut roots: Vec<PathBuf> = Vec::new();
        if include_paths.is_empty() {
            roots.push(cwd.clone());
        } else {
            roots.extend(include_paths.iter().map(|p| absolutise(p)));
        }
        if let Some(datadir) = std::env::var_os("Agda_datadir") {
            roots.push(absolutise(&PathBuf::from(datadir).join("lib").join("prim")));
        }
        if let Some(root) = module_root(input, module_name) {
            roots.push(root);
        }
        roots.dedup();

        FileImports {
            roots,
            loading: Vec::new(),
            cache: HashMap::new(),
            next_hash: 1,
            failures: Vec::new(),
            imported: Vec::new(),
        }
    }

    /// Take the loaded modules' declarations, in dependency order.
    ///
    /// `&mut self` and a move rather than a borrow, because the caller feeds
    /// them to the type checker after the [`ScopeM`] that borrowed this
    /// resolver has been dropped, and the declarations are large enough that
    /// cloning them would be a measurable waste.
    ///
    /// [`ScopeM`]: agda_syntax::scope::monad::ScopeM
    pub fn take_imported(&mut self) -> Vec<Imported> {
        std::mem::take(&mut self.imported)
    }

    /// The file a dotted module name would live in, if any root has it.
    ///
    /// The name-based half of [`find`](Self::find), split out for
    /// `crate::iface`: deciding whether a cached interface is still current
    /// means re-resolving every module in the recorded cone **by name**, on
    /// the include path in force *now*.  Resolving by the recorded *path*
    /// instead would be the one wrong answer here — a changed `-i` order can
    /// make the same name resolve to a different file, and a path-keyed check
    /// would hash the old file, find it unchanged, and accept.
    ///
    /// Module name components cannot contain `.`, so splitting the dotted name
    /// is the inverse of the `to_string` that produced it.
    pub fn locate_dotted(&self, dotted: &str) -> Option<PathBuf> {
        let parts: Vec<String> = dotted.split('.').map(ToOwned::to_owned).collect();
        self.locate_parts(&parts)
    }

    /// The file `x` would live in, if any root has it.
    fn find(&self, x: &CQName) -> Option<PathBuf> {
        let parts: Vec<String> = x.qname_parts().iter().map(ToString::to_string).collect();
        self.locate_parts(&parts)
    }

    fn locate_parts(&self, parts: &[String]) -> Option<PathBuf> {
        for root in &self.roots {
            let mut stem = root.clone();
            for p in parts {
                stem.push(p);
            }
            for ext in crate::pipeline::SUPPORTED_EXTENSIONS {
                // `SUPPORTED_EXTENSIONS` carries the leading dot, and
                // `set_extension` does not want one.
                let candidate = PathBuf::from(format!("{}{ext}", stem.display()));
                if candidate.is_file() {
                    return Some(candidate);
                }
            }
        }
        None
    }

    /// Load `path` as module `x`, with `self` as the resolver for *its*
    /// imports.
    fn load(&mut self, x: &CQName, path: &Path) -> Result<ImportedScope, String> {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::parser::monad::ParseFlags;
        use agda_syntax::position::{RangeFile, SrcFile};
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;
        use agda_utils::AbsolutePath;

        let abs = AbsolutePath::new(path).map_err(|e| e.to_string())?;
        let bytes = std::fs::read(abs.as_path()).map_err(|e| e.to_string())?;
        let text = agda_utils::utf8::decode_text(&bytes)
            .ok_or_else(|| "not valid UTF-8".to_owned())?;
        // Literate modules are not illiterated here; `.agda` is checked first
        // by `find`, so this only bites on a module that exists *only* as
        // `.lagda*`.
        let src = SrcFile::register(RangeFile {
            path: abs,
            name: None,
        });
        let m = module_parser(Lexer::new(src, &text, ParseFlags::DEFAULT))
            .map_err(|e| e.to_string())?;

        let hash = ModuleNameHash(self.next_hash);
        self.next_hash += 1;
        self.loading.push(x.to_string());
        // `self` is the resolver for the nested check too, so `A` importing
        // `B` importing `C` works and shares one cache.  The borrow ends with
        // `sm`, before `loading` is popped.
        let checked = {
            let mut sm = ScopeM::new(self);
            sm.supply = NameIdSupply::new(hash);
            scope_check_module(&mut sm, &m)
        };
        self.loading.pop();

        let info = checked.map_err(|e: ScopeError| e.to_string())?;
        let scope = info.scope;
        let name = scope.current.clone();
        // Everything the load defined *except* the anonymous root module.
        //
        // Both halves of that matter.  The root has to go: `scope_check_import`
        // merges what we return straight into `ScopeInfo::modules`, so handing
        // back a scope keyed by `ModuleName::none()` would replace the
        // importer's own root scope with this file's and every top-level name
        // the importer had bound would vanish.
        //
        // But the rest has to *stay*, including modules that are not under
        // `name`.  A module we loaded transitively -- `Agda.Builtin.Nat`
        // reaching `Agda.Builtin.Bool` -- is referred to by the scopes we do
        // return, and `ScopeInfo::module_scope` is a `fromMaybe
        // __IMPOSSIBLE__`: dropping it turns the first `recompute_inverse_scope`
        // in the importer into a panic.  (Measured: filtering to `name`'s
        // subtree crashed 225 of the 1993 `Succeed` files.)  Nothing collides,
        // because every load mints its names under its own `ModuleNameHash`
        // and `Name`'s equality is its `NameId`.
        let modules = scope
            .modules
            .iter()
            .filter(|(m, _)| !m.is_null())
            .map(|(m, s)| (m.clone(), s.clone()))
            .collect();
        // Post-order: every module this one imported was pushed by its own
        // `load`, which ran and returned inside the `scope_check_module` above.
        self.imported.push(Imported {
            name: x.to_string(),
            decls: info.decls,
            source_hash: agda_utils::hash::hash_text(&text),
        });
        Ok(ImportedScope { name, modules })
    }
}

impl ImportResolver for FileImports {
    fn resolve_import(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        let key = x.to_string();
        if let Some(hit) = self.cache.get(&key) {
            return Ok(hit.clone());
        }
        // A cycle: upstream this is a `CyclicModuleDependency` error.  We
        // break it by reporting the module as unfound, which makes the
        // *importer* fail with a name that is missing for a stated reason,
        // rather than recursing until the stack runs out.
        if self.loading.contains(&key) {
            self.failures
                .push((key.clone(), "cyclic import".to_owned()));
            return Ok(None);
        }
        if self.loading.len() >= MAX_DEPTH {
            self.failures
                .push((key.clone(), format!("import chain deeper than {MAX_DEPTH}")));
            return Ok(None);
        }

        let found = match self.find(x) {
            Some(p) => p,
            None => {
                self.failures
                    .push((key.clone(), "no such file on the include path".to_owned()));
                self.cache.insert(key, None);
                return Ok(None);
            }
        };
        let loaded = match self.load(x, &found) {
            Ok(s) => Some(s),
            Err(why) => {
                self.failures
                    .push((key.clone(), format!("{}: {why}", found.display())));
                None
            }
        };
        self.cache.insert(key, loaded.clone());
        Ok(loaded)
    }
}

/// `rootNameModule`: the directory `input` is rooted at, given that it
/// declares module `name`.
///
/// `test/Succeed/A/B.agda` declaring `module A.B` roots at `test/Succeed`;
/// declaring `module B` it roots at `test/Succeed/A`.  Returns `None` if the
/// path is too shallow for the name, which upstream treats as
/// `ModuleNameDoesntMatchFileName`.
fn module_root(input: &Path, name: &CQName) -> Option<PathBuf> {
    let qualifiers = name.qname_parts().len().checked_sub(1)?;
    let mut dir = input.parent()?.to_path_buf();
    for _ in 0..qualifiers {
        if !dir.pop() {
            return None;
        }
    }
    dir.canonicalize().ok().or(Some(dir))
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::concrete::name::simple_name;

    fn qname(parts: &[&str]) -> CQName {
        let mut it = parts.iter().rev();
        let mut q = CQName::QName(simple_name(it.next().expect("non-empty")));
        for p in it {
            q = CQName::Qual(simple_name(p), Box::new(q));
        }
        q
    }

    #[test]
    fn a_qualified_name_strips_one_directory_per_qualifier() {
        let f = Path::new("/t/Succeed/A/B.agda");
        assert_eq!(
            module_root(f, &qname(&["A", "B"])),
            Some(PathBuf::from("/t/Succeed"))
        );
        assert_eq!(
            module_root(f, &qname(&["B"])),
            Some(PathBuf::from("/t/Succeed/A"))
        );
        // Too shallow for the name: no root.
        assert_eq!(module_root(Path::new("/B.agda"), &qname(&["A", "B"])), None);
    }

    /// The search path is what makes the resolver predictable, so its order is
    /// asserted rather than assumed: `-i` first, in the order given, then the
    /// file's own root.
    #[test]
    fn roots_are_the_include_paths_then_the_files_own_root() {
        let r = FileImports::new(
            &[PathBuf::from("/a"), PathBuf::from("/b")],
            Path::new("/t/Succeed/X.agda"),
            &qname(&["X"]),
        );
        assert_eq!(r.roots[0], PathBuf::from("/a"));
        assert_eq!(r.roots[1], PathBuf::from("/b"));
        assert_eq!(r.roots.last(), Some(&PathBuf::from("/t/Succeed")));
    }

    /// `A/B/C.agda`, not `A.B.C.agda`: the search builds a path, not a name.
    #[test]
    fn a_module_name_becomes_a_path() {
        let dir = tempdir();
        let nested = dir.join("A").join("B");
        std::fs::create_dir_all(&nested).expect("mkdir");
        std::fs::write(nested.join("C.agda"), "module A.B.C where\n").expect("write");
        let r = FileImports::new(std::slice::from_ref(&dir), &dir.join("Main.agda"), &qname(&["Main"]));
        assert_eq!(r.find(&qname(&["A", "B", "C"])), Some(nested.join("C.agda")));
        assert_eq!(r.find(&qname(&["A", "B", "D"])), None);
    }

    /// The end-to-end property: a name defined in an imported module resolves
    /// in the importing one.
    #[test]
    fn an_imported_name_comes_into_scope() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("Lib.agda"), "module Lib where\npostulate A : Set\n")
            .expect("write");
        let main = "module Main where\nopen import Lib\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports =
            FileImports::new(std::slice::from_ref(&dir), &dir.join("Main.agda"), &qname(&["Main"]));
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let mut sm = ScopeM::new(&mut imports);
        let info = scope_check_module(&mut sm, &m).expect("checks");
        assert!(
            sm.unresolved_imports.is_empty(),
            "{:?}",
            sm.unresolved_imports
        );
        assert!(info
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "A"));
        // The importer's own top-level bindings survived the merge: this is
        // the `ModuleName::none()` hazard `load` filters for.
        assert!(info
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "b"));
    }

    /// The other half of the end-to-end property, and the one that was
    /// missing: a name defined in an imported module reaches the importing
    /// module's **signature**, not just its scope.
    ///
    /// Asserted through `typecheck::check_cone` rather than by counting
    /// definitions, because what the bug did was raise `NoSuchName`, and the
    /// only thing that proves it does not any more is that it does not.
    #[cfg(feature = "typecheck")]
    #[test]
    fn an_imported_name_reaches_the_signature() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        // No `Agda.Primitive` on the roots, so `import_primitives` synthesises
        // the sorts and this exercises the import path and nothing else.
        std::fs::write(
            dir.join("Lib.agda"),
            "module Lib where\npostulate A : Set\npostulate a : A\n",
        )
        .expect("write");
        let main = "module Main where\nopen import Lib\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports = FileImports::new(
            std::slice::from_ref(&dir),
            &dir.join("Main.agda"),
            &qname(&["Main"]),
        );
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let info = {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks")
        };
        let imported = imports.take_imported();
        // `Agda.Primitive` is probed on every file and is not on the roots
        // here, so `Lib` is the only load that succeeded.
        assert_eq!(
            imported.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
            vec!["Lib"]
        );
        assert!(!imported[0].decls.is_empty());

        // This fixture's cone checks completely, so since the success arm
        // landed it *certifies* — which is a stronger demonstration of the
        // property under test than the `Unsupported` line this originally
        // asserted. Either outcome proves the import reached the signature;
        // only a rejection, or a complaint about a missing definition, would
        // falsify it.
        let why = match crate::typecheck::check_cone(&imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
            crate::typecheck::Verdict::Error { name, .. } => {
                panic!("rejected as [{name}]")
            }
            // Certified. `Lib.A` and `Lib.a` must have been in the signature
            // for this module to have checked at all, which is the whole point.
            crate::typecheck::Verdict::Checked(_) => return,
        };
        // The whole point.  Before this change the line said
        // "…has no definition in the signature: Lib.A".
        assert!(
            !why.contains("has no definition in the signature"),
            "{why}"
        );
        // And the cone really did contribute: `A` and `a`.
        assert!(why.contains("contributed 2 definition(s)"), "{why}");
    }

    /// A definition inside a nested `module` of an import reaches the
    /// signature too, and a declaration this build cannot check costs only
    /// itself.
    ///
    /// This is what `typecheck::seed_decls` descending into a `Section` buys:
    /// the whole file arrives as one `Section`, so a driver that treated a
    /// top-level declaration as the retry boundary would have exactly one
    /// boundary per module and the first construct this build cannot check
    /// would cost every definition in the file.
    #[cfg(feature = "typecheck")]
    #[test]
    fn a_nested_definition_survives_a_sibling_this_build_cannot_check() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(
            dir.join("Lib.agda"),
            // `Inner.A` is nested one module deep; `Param` is parameterised,
            // which `rules::decl::check_section` refuses, and it sits between
            // two declarations that check.
            "module Lib where\n\
             module Inner where\n\
             \x20 postulate A : Set\n\
             module Param (X : Set) where\n\
             \x20 postulate P : Set\n\
             postulate C : Set\n",
        )
        .expect("write");
        let main = "module Main where\nopen import Lib\nopen Inner\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports = FileImports::new(
            std::slice::from_ref(&dir),
            &dir.join("Main.agda"),
            &qname(&["Main"]),
        );
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let info = {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks")
        };
        let imported = imports.take_imported();
        let why = match crate::typecheck::check_cone(&imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
            crate::typecheck::Verdict::Error { name, .. } => panic!("rejected as [{name}]"),
            // The "sibling this build cannot check" was a parameterised module,
            // and `checkSection` has since landed, so the cone now checks
            // completely and certifies. That demonstrates the property under
            // test more strongly than the Unsupported line did: `Inner.A` is
            // two `Section`s deep, the walker had to descend to reach it, and
            // `Main`s `postulate b : A` could not have checked otherwise.
            crate::typecheck::Verdict::Checked(_) => return,
        };
        // `Inner.A` and `C`: the parameterised module cost itself and nothing
        // else.  `Inner.A` is the one that matters — it is two `Section`s deep
        // and the walker had to descend to reach it.
        assert!(why.contains("contributed"), "{why}");
        assert!(
            !why.contains("has no definition in the signature"),
            "{why}"
        );
    }

    /// Dependency order, which is what makes the cone elaborable at all: `C`
    /// has to have a signature before `B` mentions it, and `B` before `A`.
    #[test]
    fn loaded_modules_come_back_in_dependency_order() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("C.agda"), "module C where\npostulate C : Set\n")
            .expect("write");
        std::fs::write(
            dir.join("B.agda"),
            "module B where\nopen import C\npostulate B : Set\n",
        )
        .expect("write");
        // `A` imports both, so `B`'s load pulls `C` in first and `A`'s own
        // `import C` is served from the cache rather than loaded twice.
        let a = "module A where\nopen import B\nopen import C\n";
        std::fs::write(dir.join("A.agda"), a).expect("write");

        let mut imports = FileImports::new(
            std::slice::from_ref(&dir),
            &dir.join("A.agda"),
            &qname(&["A"]),
        );
        let text = agda_utils::utf8::decode_text(a.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks");
        }
        assert_eq!(
            imports
                .take_imported()
                .iter()
                .map(|i| i.name.as_str())
                .collect::<Vec<_>>(),
            vec!["C", "B"],
            "post-order, and the diamond's shared vertex exactly once"
        );
    }

    /// A cycle is broken, not recursed.  Both files fail to supply the other's
    /// names, and neither hangs.
    #[test]
    fn a_cyclic_import_terminates() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("P.agda"), "module P where\nopen import Q\n").expect("write");
        let q = "module Q where\nopen import P\n";
        std::fs::write(dir.join("Q.agda"), q).expect("write");

        let mut imports = FileImports::new(std::slice::from_ref(&dir), &dir.join("Q.agda"), &qname(&["Q"]));
        let text = agda_utils::utf8::decode_text(q.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let mut sm = ScopeM::new(&mut imports);
        let _ = scope_check_module(&mut sm, &m);
        assert!(imports.failures.iter().any(|(_, why)| why == "cyclic import"));
    }

    /// A scratch directory that does not collide between tests.  No
    /// `tempfile` dependency: the workspace has none and one test module is
    /// not a reason to add one.
    fn tempdir() -> PathBuf {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let d = std::env::temp_dir().join(format!(
            "ragda-imports-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("mkdir");
        d
    }
}
