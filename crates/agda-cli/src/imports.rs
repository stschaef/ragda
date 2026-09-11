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
//! * **Sorts are not shared.**  A module scope-checked here synthesises its
//!   own `Agda.Primitive` when the real one is not on the roots, so its `Set`
//!   is a different `QName` from the importer's.  Scope checking cannot tell;
//!   a type checker would, which is why this note is here.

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
        }
    }

    /// The file `x` would live in, if any root has it.
    fn find(&self, x: &CQName) -> Option<PathBuf> {
        let parts: Vec<String> = x.qname_parts().iter().map(ToString::to_string).collect();
        for root in &self.roots {
            let mut stem = root.clone();
            for p in &parts {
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
            scope_check_module(&mut sm, &m).map(|info| info.scope)
        };
        self.loading.pop();

        let scope = checked.map_err(|e: ScopeError| e.to_string())?;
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
