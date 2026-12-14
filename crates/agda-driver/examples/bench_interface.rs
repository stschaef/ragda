//! The warm re-check benchmark.
//!
//! > separates interface-loading RSS from checking RSS — the single biggest
//! > lever for interactive use
//!
//! It had never been run, because until now no `.agdai` had ever been written.
//!
//! Two columns, one method:
//!
//! ```text
//!   cold   parse, scope-check, check_decls, write the interface
//!   warm   read the interface and relocate it, nothing else
//! ```
//!
//! Each is a *separate process* (`--phase cold` / `--phase warm`), so peak RSS
//! is the process's own and can be taken by `/run/current-system/sw/bin/time
//! -v` without the other phase's allocations in it.  Measuring both in one
//! process would give the cold column's high-water mark to the warm one and
//! the whole point of the benchmark would be lost.
//!
//! ```sh
//! cargo run --release -p agda-driver --example bench_interface -- \
//!     --phase cold M.agda /tmp/M.agdai
//! ```

use std::path::{Path, PathBuf};
use std::time::Instant;

use agda_driver::interaction::imports;
use agda_syntax::parser::grammar::module_parser;
use agda_syntax::parser::lexer::Lexer;
use agda_syntax::parser::monad::ParseFlags;
use agda_syntax::scope::monad::{NoImports, ScopeM};
use agda_syntax::translation::concrete_to_abstract::scope_check_module;
use agda_tc::syntax_internal::Terms;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut phase = "cold";
    let mut rest: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--phase" {
            phase = Box::leak(args[i + 1].clone().into_boxed_str());
            i += 2;
        } else {
            rest.push(args[i].clone());
            i += 1;
        }
    }
    let need = if phase == "warm" { 1 } else { 2 };
    if rest.len() < need {
        eprintln!("usage: bench_interface [--phase cold|warm] SOURCE.agda OUT.agdai");
        std::process::exit(2);
    }
    let source = PathBuf::from(&rest[0]);
    let out = PathBuf::from(rest.last().unwrap());

    match phase {
        "cold" => cold(&source, &out),
        "warm" => warm(&out),
        other => {
            eprintln!("unknown phase {other}");
            std::process::exit(2);
        }
    }
}

fn cold(source: &Path, out: &Path) {
    let t0 = Instant::now();
    let code = std::fs::read_to_string(source).expect("read source");

    let abs = agda_utils::AbsolutePath::new(source).expect("absolute path");
    let src_file = agda_syntax::position::SrcFile::from_path(abs);
    let cst = match module_parser(Lexer::new(src_file, &code, ParseFlags::DEFAULT)) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("parse failed: {e}");
            std::process::exit(1);
        }
    };
    let t_parse = t0.elapsed();

    let mut nothing = NoImports;
    let mut sm = ScopeM::new(&mut nothing);
    let info = match scope_check_module(&mut sm, &cst) {
        Ok(i) => i,
        Err(e) => {
            eprintln!("scope check failed: {e:?}");
            std::process::exit(1);
        }
    };
    drop(sm);
    let t_scope = t0.elapsed();

    let (st, checked) = imports::check_decls(&info.decls);
    let t_check = t0.elapsed();

    // A stand-in certificate: this example is a *measurement* harness, not the
    // binary, and it deliberately does not run the post-pass audit.  The image
    // it writes is therefore not one `ragda` would accept on a warm run — it
    // records a certificate that no `Ledger::certify` issued — which is why
    // this file lives in `examples/` and not on the load path.
    let rows = [format!("bench_interface: {} declaration(s)", info.decls.len())];
    let defs: Vec<&agda_tc::monad::state::Definition> = st.definitions().collect();
    let module = info.module_name();
    let writing = imports::Writing {
        module: &module,
        source_hash: agda_tc::serialise::hash::hash_text(&code),
        imported: &[],
        unresolved: &[],
        options_hash: 0,
        certificate: Some(&rows),
        // A measurement harness renders nothing, so the `WARNINGS` section is
        // absent and the image is the size the benchmark is about.
        warnings: "",
        defs: &defs,
        top_level: true,
        deps: None,
        scope: &[],
        builtins: None,
        sections: &[],
        cc: None,
        display_forms: None,
        report: &[],
        highlighting: &[],
    };
    let written = match imports::write_interface(out, &st, &writing) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("write failed: {e}");
            std::process::exit(1);
        }
    };
    let t_write = t0.elapsed();

    println!("phase=cold");
    println!("declarations={}", checked.declarations);
    println!("definitions={}", written.definitions);
    println!("raised={}", checked.raised);
    println!("image_bytes={}", written.bytes);
    println!("source_bytes={}", code.len());
    println!("ms_parse={:.3}", t_parse.as_secs_f64() * 1e3);
    println!(
        "ms_scope={:.3}",
        (t_scope - t_parse).as_secs_f64() * 1e3
    );
    println!(
        "ms_check={:.3}",
        (t_check - t_scope).as_secs_f64() * 1e3
    );
    println!(
        "ms_encode={:.3}",
        (t_write - t_check).as_secs_f64() * 1e3
    );
    println!("ms_total={:.3}", t_write.as_secs_f64() * 1e3);
}

fn warm(out: &Path) {
    let t0 = Instant::now();
    let mut t = Terms::new();
    let decoded = match imports::read_interface(out, &mut t) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("read failed: {e}");
            std::process::exit(1);
        }
    };
    let dt = t0.elapsed();
    println!("phase=warm");
    println!("definitions={}", decoded.defs.len());
    println!("nodes={}", decoded.nodes.len());
    println!("image_bytes={}", std::fs::metadata(out).unwrap().len());
    println!("ms_load={:.3}", dt.as_secs_f64() * 1e3);
    // Keep it alive so the peak is the loaded arena, not a freed one.
    std::hint::black_box(&decoded);
    std::hint::black_box(&t);
}
