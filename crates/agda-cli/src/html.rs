//! The HTML backend: `Agda.Interaction.Highlighting.HTML.Backend`, run the
//! way `Agda.Compiler.Backend.compilerMain` runs a backend after a check.
//!
//! `compilerMain` calls `preCompile` (`preCompileHtml`: log the "generated
//! for ALL files" warning, then `prepareCommonDestinationAssets`), then
//! `doCompile` (`Agda.Compiler.Common`), which visits `Agda.Primitive` and
//! then the main module, each module after the modules it imports
//! (`iImportedModules`, in `Ord TopLevelModuleName` order), each once; for
//! each, `postModuleHtml` writes `defaultPageGen` of its source and its
//! `iHighlighting`.  The page itself is
//! `agda_driver::interaction::highlighting::html`.
//!
//! # Deviation from the Haskell original
//!
//! Upstream every interface holds `iHighlighting`.  Here only an interaction
//! load that logs its highlighting computes it (see
//! `crate::interaction::PipelineLoader::import_highlighting`, which this
//! follows), so each module of the cone is loaded once more as the main
//! module of an interaction load with highlighting on: answered from its
//! interface when that recorded the highlighting, and otherwise checked,
//! which writes an interface that records it.  Every page is rendered before
//! anything is written: a module whose highlighting this build cannot
//! produce exactly, or whose page `HTML.Base` reaches with
//! `__IMPOSSIBLE__`, refuses the whole run, and no file is written.

use crate::options::Invocation;
use crate::pipeline::Outcome;
use agda_driver::interaction::highlighting::html as h;
use agda_driver::interaction::highlighting::precise::HighlightingInfo;
use agda_syntax::common::FileType;
use std::path::{Path, PathBuf};

/// `htmlOptsOfFlags`.
pub fn options_of(inv: &Invocation) -> h::HtmlOptions {
    let f = &inv.html;
    h::HtmlOptions {
        dir: f.dir.clone(),
        // `parseHtmlHighlightFlag` accepted it when the option was parsed.
        highlight: h::HtmlHighlight::parse(&f.highlight).unwrap_or_default(),
        highlight_occurrences: f.highlight_occurrences,
        css_file: f.css_file.clone(),
    }
}

/// `iFileType`: what `parseFile` decides from the file's extension.
fn file_type_of(p: &Path) -> Option<FileType> {
    let s = p.to_string_lossy();
    if s.ends_with(".agda") {
        return Some(FileType::AgdaFileType);
    }
    agda_syntax::parser::literate::literate_processors(false)
        .into_iter()
        .find(|(ext, _)| s.ends_with(ext.as_str()))
        .map(|(_, (_, ft))| ft)
}

/// A module's `iHighlighting`, with `hashText` of the source it was computed
/// for, and the cone of the load that computed it when that load checked the
/// module rather than replaying its interface.
struct ModuleInfo {
    info: HighlightingInfo,
    text_hash: u64,
    graph: Option<crate::pipeline::ConeGraph>,
    /// The module's `optVerbose` after its own options (`None`: the
    /// command line's), which `setInterface` puts in force for its page.
    verbose: Option<crate::options::Verbosity>,
}

/// Load `file` as the main module of an interaction load with highlighting
/// on, and take its `iHighlighting`.  `check` forbids answering it from its
/// interface, so that the load records the cone it walked.
fn module_highlighting(inv: &Invocation, file: &Path, check: bool) -> Result<ModuleInfo, String> {
    let mut inv = inv.clone();
    inv.agda.input_file = Some(file.to_path_buf());
    inv.ragda.interaction_load = true;
    inv.ragda.interaction_highlighting = true;
    inv.ragda.interaction_no_replay = check;
    let drain = || {
        let _ = crate::take_running_info();
        let _ = crate::typecheck::take_highlighting();
        let _ = crate::warnings::take_interaction_warnings();
        let _ = crate::warnings::take_module_report();
    };
    drain();
    let out = crate::pipeline::run(&inv);
    drain();
    let replayed = crate::pipeline::take_replayed();
    let _ = crate::pipeline::take_load_files();
    let visit = crate::pipeline::take_main_visit();
    let _ = crate::pipeline::take_loaded_on_success();
    let graph = crate::pipeline::take_cone_graph();
    let verbose = crate::pipeline::take_main_verbose().flatten();
    let shown = file.display();
    match out {
        Outcome::Ok { .. } => match (replayed, visit) {
            (Some(r), _) => Ok(ModuleInfo { info: r.info, text_hash: r.text_hash, graph: None, verbose }),
            (None, Some(v)) => match v.info {
                Some(info) => Ok(ModuleInfo { info, text_hash: v.text_hash, graph, verbose }),
                None => Err(format!("loading {shown} again did not compute its iHighlighting")),
            },
            (None, None) => Err(format!("loading {shown} again recorded neither its interface nor its files")),
        },
        Outcome::Goals(_) => Err(format!(
            "{shown} has unsolved goals, and the iHighlighting of a module with goals (its \
             unsolved-meta highlighting) is not computed"
        )),
        Outcome::Failed { .. } => Err(format!("loading {shown} again failed, which the check did not")),
        Outcome::Unsupported { stage, detail } => {
            Err(format!("loading {shown} again: {}: {detail}", stage.name()))
        }
    }
}

/// `projectRoot file m`: the file's directory less one component per part
/// of the module name, made absolute.
fn project_root(file: &Path, module: &str) -> Option<PathBuf> {
    let mut root = std::path::absolute(file).ok()?;
    for _ in module.split('.') {
        if !root.pop() {
            return None;
        }
    }
    Some(root)
}

/// A batch run's include paths, anchored where `Agda.Main`'s
/// `setCommandLineOptions` anchors them, the working directory (`.` when
/// there are none), so that the interaction loads of [`compile`] resolve
/// imports as the batch check did.
pub fn anchor_batch_include_paths(inv: &mut Invocation) {
    let Ok(cwd) = std::env::current_dir() else { return };
    inv.agda.include_paths = if inv.agda.include_paths.is_empty() {
        vec![cwd]
    } else {
        inv.agda.include_paths.iter().map(|p| cwd.join(p)).collect()
    };
}

/// One page, rendered, and where it goes.
struct Page {
    /// `pretty moduleName`.
    module: String,
    /// `htmlOptDir opts </> modToFile moduleName ext`, as logged.
    target: String,
    contents: String,
    /// Whether its `Generating HTML` line is printed.
    logged: bool,
}

/// `doCompile`'s order: `Agda.Primitive` (when it was visited), then the
/// main module, each module after its imports in `iImportedModules` order
/// (`Set.toAscList`, which is by `moduleNameId`), each once.
fn compile_order(graph: &crate::pipeline::ConeGraph) -> Vec<usize> {
    use std::collections::HashMap;
    let index: HashMap<&str, usize> =
        graph.modules.iter().enumerate().rev().map(|(k, (n, _, _))| (n.as_str(), k)).collect();
    fn visit(
        k: usize,
        graph: &crate::pipeline::ConeGraph,
        index: &HashMap<&str, usize>,
        done: &mut Vec<bool>,
        out: &mut Vec<usize>,
    ) {
        if done[k] {
            return;
        }
        let mut deps: Vec<&String> = graph.modules[k].2.iter().collect();
        deps.sort_by_key(|n| agda_syntax::top_level_module_name::hash_dotted_module_name(n).0);
        for d in deps {
            // `getVisitedModule`: an import that was not visited is skipped.
            if let Some(&j) = index.get(d.as_str()) {
                visit(j, graph, index, done, out);
            }
        }
        out.push(k);
        done[k] = true;
    }
    let mut done = vec![false; graph.modules.len()];
    let mut out = Vec::new();
    if let Some(&p) = index.get("Agda.Primitive") {
        visit(p, graph, &index, &mut done, &mut out);
    }
    visit(0, graph, &index, &mut done, &mut out);
    out
}

/// `copyFile`: the bytes of `from` at `to`, replacing what is there, by way
/// of a temporary file in the same directory (as `System.Directory`'s
/// `copyFile` does, so a read-only file in the way is replaced, not written
/// through).
fn copy_file(from: &Path, to: &Path) -> std::io::Result<()> {
    let bytes = std::fs::read(from)?;
    let dir = to.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let tmp = dir.join(format!(
        ".{}.copyFile.tmp",
        to.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
    ));
    std::fs::write(&tmp, bytes)?;
    if let Ok(m) = std::fs::metadata(from) {
        let _ = std::fs::set_permissions(&tmp, m.permissions());
    }
    std::fs::rename(&tmp, to)
}

/// `getDataFileName (htmlDataDir </> f)`.
fn data_file(f: &str) -> PathBuf {
    crate::imports::data_dir().join(h::HTML_DATA_DIR).join(f)
}

/// `compilerMain htmlBackend' IsMain` for the module in `main`, which this
/// run has just checked.  `Ok` is the log lines (`reportS "html" 1`) the
/// verbosity lets through, in order, each to be printed as a line; `Err` is why the backend refused,
/// in which case nothing was written.
pub fn compile(inv: &Invocation, main: &Path) -> Result<Vec<String>, String> {
    let opts = options_of(inv);
    // The main module, checked again so that the load records its cone.
    let main_info = module_highlighting(inv, main, true)?;
    let Some(graph) = main_info.graph.clone() else {
        return Err("loading the main module again did not record its cone".to_owned());
    };
    // Every other module is loaded as the main module of its own load, and
    // an interaction load anchors relative include paths at the loaded
    // file's project root (`crate::pipeline::interaction_include_dirs`):
    // anchor them at the main module's, as its load did, so that each load
    // resolves imports as the check did.
    let mut inv = inv.clone();
    if let Some(root) = project_root(main, &graph.modules[0].0) {
        inv.agda.include_paths = if inv.agda.include_paths.is_empty() {
            vec![root]
        } else {
            inv.agda.include_paths.iter().map(|p| root.join(p)).collect()
        };
    }
    let inv = &inv;
    let order = compile_order(&graph);
    let mut infos: Vec<Option<ModuleInfo>> = (0..graph.modules.len()).map(|_| None).collect();
    infos[0] = Some(main_info);
    let mut pages = Vec::with_capacity(order.len());
    for k in order {
        let (name, path, _) = &graph.modules[k];
        let Some(path) = path else {
            return Err(format!("the cone records no file for module {name}"));
        };
        let file = Path::new(path.as_str());
        let mi = match infos[k].take() {
            Some(mi) => mi,
            None => module_highlighting(inv, file, false)?,
        };
        // `iSource`: the text the highlighting was computed for.
        let text = std::fs::read(file)
            .ok()
            .and_then(|b| agda_utils::utf8::decode_text(&b))
            .ok_or_else(|| format!("{} no longer reads as text", file.display()))?;
        if agda_utils::hash::hash_text(&text) != mi.text_hash {
            return Err(format!("{} changed while its HTML was generated", file.display()));
        }
        // `setInterface`: the module's own options are in force for its
        // `reportS "html" 1`.
        let logged = {
            let mut at = inv.clone();
            if let Some(v) = &mi.verbose {
                at.agda.pragma_options.verbose = v.clone();
            }
            crate::verbosity_at(&at, &["html"]) >= 1
        };
        let ft = file_type_of(file).ok_or_else(|| format!("{} has no Agda file type", file.display()))?;
        let contents = h::render_source_file(&opts, name, ft, &text, &mi.info)
            .map_err(|why| format!("module {name}: {why}"))?;
        let ext = h::highlighted_file_ext(opts.highlight, ft);
        let target = h::combine_path(&opts.dir, &h::mod_to_file(name, ext));
        pages.push(Page { module: name.clone(), target, contents, logged });
    }
    // `preCompileHtml`'s log, then `prepareCommonDestinationAssets`.
    // `inCompilerEnv` runs it under the command line's options.
    let mut logs = Vec::new();
    if crate::verbosity_at(inv, &["html"]) >= 1 {
        logs.push(
            "Warning: HTML is currently generated for ALL files which can be\n\
             reached from the given module, including library files.\n"
                .to_owned(),
        );
    }
    let io = |what: &str, e: std::io::Error| format!("{what}: {e}");
    let dir = Path::new(&opts.dir);
    std::fs::create_dir_all(if opts.dir.is_empty() { Path::new(".") } else { dir })
        .map_err(|e| io(&format!("creating {}", opts.dir), e))?;
    if opts.css_file.is_none() {
        let to = h::combine_path(&opts.dir, h::DEFAULT_CSS_FILE);
        copy_file(&data_file(h::DEFAULT_CSS_FILE), Path::new(&to)).map_err(|e| io(&format!("copying {to}"), e))?;
    }
    if opts.highlight_occurrences {
        let to = h::combine_path(&opts.dir, h::OCCURRENCE_HIGHLIGHT_JS_FILE);
        copy_file(&data_file(h::OCCURRENCE_HIGHLIGHT_JS_FILE), Path::new(&to))
            .map_err(|e| io(&format!("copying {to}"), e))?;
    }
    // `postModuleHtml`: `defaultPageGen`, one module at a time.
    for p in pages {
        if p.logged {
            logs.push(format!("Generating HTML for {} ({}).", p.module, p.target));
        }
        std::fs::write(&p.target, p.contents).map_err(|e| io(&format!("writing {}", p.target), e))?;
    }
    Ok(logs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_first_then_imports_before_importers() {
        let m = |n: &str, d: &[&str]| (n.to_owned(), None, d.iter().map(|s| (*s).to_owned()).collect());
        let g = crate::pipeline::ConeGraph {
            modules: vec![
                m("A", &["Agda.Builtin.Nat"]),
                m("Agda.Builtin.Nat", &["Agda.Builtin.Bool", "Agda.Primitive"]),
                m("Agda.Builtin.Bool", &["Agda.Primitive"]),
                m("Agda.Primitive", &[]),
            ],
        };
        assert_eq!(compile_order(&g), vec![3, 2, 1, 0]);
    }
}
