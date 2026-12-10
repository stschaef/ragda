//! Mirrors `Agda.Interaction.AgdaTop`.
//!
//! The read-eval-print loop shared by the Emacs and JSON frontends: read one
//! `IOTCM` line from stdin, run it, write the encoded responses to stdout.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream forks a thread that fills a `TChan` so that an `Cmd_abort`
//!   arriving *while a command is running* can interrupt it.  This port runs
//!   commands synchronously and has nothing long-running to interrupt (see
//!   [`crate::interaction::interaction_top`]), so `initialiseCommandQueue`,
//!   `maybeAbort` and `CommandQueue` are not ported.  The observable
//!   difference is only in the abort path, which cannot trigger here.
//! * `repl` takes its input and output explicitly instead of using stdin and
//!   stdout, so that the loop is testable without a subprocess.
//!   [`mimic_ghci`] and [`json_repl`] are the stdin/stdout instances.
//! * `optExitOnError` is honoured by returning an [`Outcome`] other than
//!   [`Outcome::Done`] rather than calling `exitWith`; the caller owns the
//!   process.

use crate::interaction::base::{parse_iotcm, Command, Interaction, ParsedIotcm};
use crate::interaction::interaction_top::{FileLoader, Raised, Session};
use crate::interaction::response::Response;
use agda_syntax::common::pretty::pretty_show;
use std::io::{BufRead, Write};

/// How a frontend turns a [`Response`] into a line of output.
pub trait Frontend {
    /// The prompt written before each command is read.
    fn prompt(&self) -> &str;
    /// One response, as one line (without the trailing newline).
    fn render(&mut self, r: &Response) -> std::io::Result<String>;
    /// Called with a command's responses before they are rendered, in the
    /// session state they were produced in; `Err` replaces them (with a
    /// refusal) when they cannot all be encoded faithfully.
    fn prepare(&mut self, _session: &Session, rs: Vec<Response>) -> Result<Vec<Response>, Vec<Response>> {
        Ok(rs)
    }
}

/// `mimicGHCi`'s encoder: elisp.
#[derive(Debug, Default)]
pub struct Emacs {
    /// `wantBufferHighlighting` for the responses being rendered, taken
    /// from the session in [`Frontend::prepare`].
    buffer_hl: Option<crate::interaction::base::ModuleToSource>,
}

impl Frontend for Emacs {
    fn prompt(&self) -> &str {
        "Agda2> "
    }
    fn render(&mut self, r: &Response) -> std::io::Result<String> {
        let mut w = write_to_temp_file;
        Ok(pretty_show(&crate::interaction::emacs_top::lispify_response_with(
            r,
            &mut w,
            self.buffer_hl.as_ref(),
        )?))
    }
    fn prepare(&mut self, session: &Session, rs: Vec<Response>) -> Result<Vec<Response>, Vec<Response>> {
        self.buffer_hl = session.buffer_highlighting_map();
        Ok(rs)
    }
}

/// `jsonREPL`'s encoder: JSON.
///
/// It carries the ranges of the interaction points the responses being
/// rendered mention (`EncodeTCM InteractionId`'s `getInteractionRange`),
/// collected by [`Frontend::prepare`].
#[derive(Debug, Default)]
pub struct Json {
    ips: crate::interaction::json_top::IpRanges,
}

impl Frontend for Json {
    fn prompt(&self) -> &str {
        "JSON> "
    }
    fn render(&mut self, r: &Response) -> std::io::Result<String> {
        let mut w = write_to_temp_file;
        // `jsonREPL`'s `BS.putStrLn <=< jsonifyResponse`: `aeson`'s `encode`,
        // keys sorted (see `crate::interaction::json`).
        crate::interaction::json_top::with_interaction_ranges(self.ips.clone(), || {
            Ok(crate::interaction::json_top::encode_response(r, &mut w)?.encode_aeson())
        })
    }
    fn prepare(&mut self, session: &Session, rs: Vec<Response>) -> Result<Vec<Response>, Vec<Response>> {
        use crate::interaction::json_top as j;
        self.ips.clear();
        for r in &rs {
            for ii in j::mentioned_interaction_points(r) {
                if let Some(rg) = session.interaction_range(ii) {
                    self.ips.insert(ii, rg);
                }
            }
        }
        // A response the encoder cannot produce faithfully refuses the
        // command's whole answer.  Highlighting never has a gap (and an
        // indirect one would write its temporary file twice).
        let mut no_temp = |_: &str| -> std::io::Result<String> { Ok(String::new()) };
        for r in &rs {
            if matches!(r, Response::Resp_HighlightingInfo(..)) {
                continue;
            }
            let res = j::with_interaction_ranges(self.ips.clone(), || j::encode_response(r, &mut no_temp));
            if let Err(e) = res {
                let msg = e.to_string();
                if let Some(why) = msg.strip_prefix(j::ENCODING_GAP) {
                    return Err(crate::interaction::interaction_top::Unimplemented {
                        command: "the JSON encoding",
                        requires: crate::interaction::interaction_top::Requires::TypeChecker,
                        detail: Some(why.to_owned()),
                    }
                    .into_responses(session.status()));
                }
            }
        }
        Ok(rs)
    }
}

/// Why the loop stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// End of input, or `Cmd_exit`.
    Done,
    /// A command line could not be read, and `--interaction-exit-on-error`
    /// was set: `exitAgdaWith CommandError`.
    CommandError,
    /// A command raised through `handleErr`, and
    /// `--interaction-exit-on-error` was set: `exitAgdaWith TCMError`.
    TCMError,
    /// A command this port cannot answer, and `--interaction-exit-on-error`
    /// was set.  Upstream would have answered it, so the caller must not
    /// report a verdict.
    Unimplemented,
}

/// `readCommand`: the next command, skipping blank lines and `--` comments.
///
/// Returns [`Command::Done`] at end of input and [`Command::Error`] for a
/// line that does not parse — with upstream's message, because
/// `test/interaction` compares it.
pub fn read_command(input: &mut impl BufRead) -> std::io::Result<Command<ParsedIotcm>> {
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(Command::Done);
        }
        let line = line.trim_end_matches(['\n', '\r']);
        let trimmed = line.trim_start();
        if trimmed.is_empty() || trimmed.starts_with("--") {
            continue;
        }
        return Ok(match parse_iotcm(line) {
            Ok(cmd) => Command::Command(cmd),
            Err(e) => Command::Error(e),
        });
    }
}

/// `repl`.
///
/// `exit_on_error` is `optExitOnError`.
pub fn repl<F: Frontend>(
    session: &mut Session,
    frontend: &mut F,
    loader: &mut dyn FileLoader,
    input: &mut impl BufRead,
    output: &mut impl Write,
    exit_on_error: bool,
) -> std::io::Result<Outcome> {
    loop {
        write!(output, "{}", frontend.prompt())?;
        output.flush()?;

        let cmd = match read_command(input)? {
            Command::Done => return Ok(Outcome::Done),
            Command::Error(e) => {
                if exit_on_error {
                    return Ok(Outcome::CommandError);
                }
                writeln!(output, "{e}")?;
                continue;
            }
            Command::Command(c) => c,
        };

        // `parseIOTCM` leaves the ranges' module name unknown; upstream fills
        // it in from the loaded file.  Nothing is loaded in this port, so
        // `Nothing` is the honest answer — and it is what upstream passes
        // too for an independent command.
        let iotcm = cmd.with_top_level_module_name(None);
        let is_exit = matches!(iotcm.interaction, Interaction::Cmd_exit);

        let result = run_catching_panics(session, &iotcm, loader);
        // The responses that went out as they happened
        // ([`Session::set_stream`]): the start of the command's answer.
        let streamed = session.take_streamed();
        // An answer that replaces the command's whole answer (a refusal, an
        // internal error) follows what went out already.
        let (responses, raised, streamed) = match result {
            Ok(Ok(rs)) => (rs, session.raised(), streamed),
            Ok(Err(u)) => (u.into_responses(session.status()), Some(Raised::Unimplemented), 0),
            Err(panic) => {
                session.forget_after_internal_error();
                let command = iotcm.interaction.constructor_name();
                (session.internal_error_responses(command, &panic), Some(Raised::Unimplemented), 0)
            }
        };
        let responses = match frontend.prepare(session, responses) {
            Ok(mut rs) => rs.split_off(streamed.min(rs.len())),
            Err(refusal) => refusal,
        };
        for r in &responses {
            writeln!(output, "{}", frontend.render(r)?)?;
        }

        // `handleErr` prints its responses and then exits.
        if exit_on_error {
            match raised {
                Some(Raised::Error) => {
                    // `agdaErrorToInt TCMError`.
                    let exit = session.exit_failure_transcript(42);
                    let exit = frontend.prepare(session, exit).unwrap_or_else(|refusal| refusal);
                    for r in &exit {
                        writeln!(output, "{}", frontend.render(r)?)?;
                    }
                    return Ok(Outcome::TCMError);
                }
                Some(Raised::Unimplemented) => return Ok(Outcome::Unimplemented),
                None => {}
            }
        }

        if is_exit {
            writeln!(output, "{}", frontend.render(&Response::Resp_DoneExiting)?)?;
            return Ok(Outcome::Done);
        }
    }
}

thread_local! {
    /// The message and location of the last panic on this thread, recorded
    /// by the hook [`run_catching_panics`] installs.
    static LAST_PANIC: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// [`Session::run_interaction`], with a panic in the command caught and
/// returned as its message.
///
/// A crash must not end the session: the editor would lose its Agda process
/// for one bad file or command.  While the command runs, a panic is
/// recorded instead of printed, because the editor reads stderr from the
/// same pipe as the responses (`RUST_BACKTRACE` set: printed as well).
fn run_catching_panics(
    session: &mut Session,
    iotcm: &crate::interaction::base::IOTCM<agda_syntax::position::Range>,
    loader: &mut dyn FileLoader,
) -> Result<Result<Vec<Response>, crate::interaction::interaction_top::Unimplemented>, String> {
    let previous = std::sync::Arc::new(std::panic::take_hook());
    let chained = previous.clone();
    let print = std::env::var_os("RUST_BACKTRACE").is_some_and(|v| !v.is_empty() && v != "0");
    std::panic::set_hook(Box::new(move |info| {
        let payload = info.payload();
        let msg = payload
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "(no message)".to_owned());
        let at = info.location().map(|l| format!(" at {}:{}", l.file(), l.line())).unwrap_or_default();
        LAST_PANIC.with(|p| *p.borrow_mut() = Some(format!("panicked{at}: {msg}")));
        if print {
            chained(info);
        }
    }));
    LAST_PANIC.with(|p| p.borrow_mut().take());
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| session.run_interaction(iotcm, loader)));
    // Put back the hook this replaced (`take_hook` leaves the default in
    // place, and `previous` may be shared with the hook being dropped).
    let _ = std::panic::take_hook();
    match std::sync::Arc::try_unwrap(previous) {
        Ok(h) => std::panic::set_hook(h),
        Err(shared) => std::panic::set_hook(Box::new(move |info| shared(info))),
    }
    // The message is the payload's own, which `catch_unwind` hands back;
    // the hook (process-wide, so another thread may have replaced it in the
    // meantime) contributes only the location, when it saw this panic.
    r.map_err(|payload| {
        let msg = payload
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "(no message)".to_owned());
        match LAST_PANIC.with(|p| p.borrow_mut().take()) {
            Some(recorded) if recorded.ends_with(&msg) => recorded,
            _ => format!("panicked: {msg}"),
        }
    })
}

/// `mimicGHCi`: the Emacs frontend on stdin/stdout.
pub fn mimic_ghci(
    session: &mut Session,
    loader: &mut dyn FileLoader,
    exit_on_error: bool,
) -> std::io::Result<Outcome> {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    session.set_stream(stream_to_stdout(Emacs::default(), |f, hl| f.buffer_hl = hl.cloned()));
    repl(
        session,
        &mut Emacs::default(),
        loader,
        &mut stdin.lock(),
        &mut stdout.lock(),
        exit_on_error,
    )
}

/// `jsonREPL`: the JSON frontend on stdin/stdout.
pub fn json_repl(
    session: &mut Session,
    loader: &mut dyn FileLoader,
    exit_on_error: bool,
) -> std::io::Result<Outcome> {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    session.json = true;
    session.set_stream(stream_to_stdout(Json::default(), |_, _| {}));
    repl(
        session,
        &mut Json::default(),
        loader,
        &mut stdin.lock(),
        &mut stdout.lock(),
        exit_on_error,
    )
}

/// [`Session::set_stream`]'s writer for stdin/stdout: each response rendered
/// by `frontend` (after `set_hl` hands it `wantBufferHighlighting`'s map),
/// written as a line and flushed.  The loop's own `StdoutLock` is held on
/// this thread, which takes the same lock again, so the lines keep their
/// order.
fn stream_to_stdout<F: Frontend + 'static>(
    mut frontend: F,
    set_hl: fn(&mut F, Option<&crate::interaction::base::ModuleToSource>),
) -> Box<dyn FnMut(&Response, Option<&crate::interaction::base::ModuleToSource>)> {
    Box::new(move |r, hl| {
        set_hl(&mut frontend, hl);
        if let Ok(line) = frontend.render(r) {
            let out = std::io::stdout();
            let mut out = out.lock();
            let _ = writeln!(out, "{line}");
            let _ = out.flush();
        }
    })
}

/// `Agda.Utils.IO.TempFile.writeToTempFile`.
///
/// Writes to a fresh file under `TMPDIR` and returns its path.  The Emacs
/// mode reads it and deletes it (`agda2-highlight-load-and-delete-action`);
/// upstream's interaction tests filter the path out of the golden files, so
/// the name is not observable.
pub fn write_to_temp_file(contents: &str) -> std::io::Result<String> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);

    let dir = std::env::temp_dir();
    std::fs::create_dir_all(&dir)?;
    for _ in 0..1000 {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!("agda2-highlighting-{}-{n}", std::process::id()));
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(mut f) => {
                f.write_all(contents.as_bytes())?;
                return Ok(path.to_string_lossy().into_owned());
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(std::io::Error::other(
        "could not create a temporary file for highlighting information",
    ))
}

/// The reader's half of [`write_to_temp_file`]: delete every file an Emacs
/// transcript names in `(agda2-highlight-load-and-delete-action "<path>")`.
/// The Emacs mode does this as it reads; a harness that plays the reader
/// (the tests here, `tests/interaction_golden.rs`) has to, or each run
/// leaves its files in the temporary directory for ever.  Only files this
/// writer could have made are touched.
pub fn delete_highlighting_temp_files(transcript: &str) {
    const ACTION: &str = "(agda2-highlight-load-and-delete-action \"";
    for (at, _) in transcript.match_indices(ACTION) {
        let rest = &transcript[at + ACTION.len()..];
        let Some(end) = rest.find('"') else { continue };
        let p = std::path::Path::new(&rest[..end]);
        if p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("agda2-highlighting-")) {
            let _ = std::fs::remove_file(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::interaction_top::NoLoader;

    fn run(script: &str) -> String {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(script.as_bytes().to_vec());
        repl(&mut session, &mut Emacs::default(), &mut NoLoader, &mut input, &mut out, false).unwrap();
        let out = String::from_utf8(out).unwrap();
        delete_highlighting_temp_files(&out);
        out
    }

    /// The `test/interaction` harness strips the prompt and collapses runs of
    /// spaces and `\n` escapes; do the same so the fixtures read like the
    /// golden files.
    fn filtered(script: &str) -> Vec<String> {
        run(script)
            .replace("Agda2> ", "")
            .lines()
            .map(|l| l.to_string())
            .filter(|l| !l.is_empty())
            .collect()
    }

    #[test]
    fn a_version_query_reproduces_the_issue1244b_transcript() {
        // `test/interaction/Issue1244b.in` is `top_command Cmd_show_version`.
        assert_eq!(
            filtered(r#"IOTCM "F.agda" None Indirect Cmd_show_version"#),
            [
                r#"(agda2-status-action "")"#,
                r#"(agda2-info-action "*Agda Version*" "Agda version 2.9.0" nil)"#,
            ]
        );
    }

    #[test]
    fn blank_lines_and_comments_are_skipped() {
        assert_eq!(
            filtered(
                "\n-- a comment\n   \nIOTCM \"F.agda\" None Indirect Cmd_show_version\n"
            )
            .len(),
            2
        );
    }

    #[test]
    fn an_unparseable_line_is_reported_and_the_loop_continues() {
        let out = filtered("nonsense\nIOTCM \"F.agda\" None Indirect Cmd_show_version");
        assert_eq!(out[0], "cannot read: nonsense");
        assert_eq!(out.len(), 3);
    }

    #[test]
    fn exit_on_error_stops_at_the_first_bad_line() {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(b"nonsense\n".to_vec());
        let outcome =
            repl(&mut session, &mut Emacs::default(), &mut NoLoader, &mut input, &mut out, true).unwrap();
        assert_eq!(outcome, Outcome::CommandError);
    }

    /// A loader whose every load is rejected the way `agda` rejects one.
    struct RejectingLoader;

    impl FileLoader for RejectingLoader {
        fn load(
            &mut self,
            _file: &str,
            _argv: &[String],
        ) -> crate::interaction::interaction_top::LoadResult {
            crate::interaction::interaction_top::LoadResult::Rejected {
                message: "F.agda:1,1-2: error: [NotInScope]\nNot in scope: x".to_owned(),
                jump_to: None,
                highlighting: None,
                warnings: Vec::new(),
                error_range: None,
                warning_highlighting: None,
                pragma_status: None,
            }
        }
    }

    /// A loader with a bug: every load panics.
    struct PanickingLoader;

    impl FileLoader for PanickingLoader {
        fn load(
            &mut self,
            _file: &str,
            _argv: &[String],
        ) -> crate::interaction::interaction_top::LoadResult {
            panic!("index out of bounds: the len is 0 but the index is 1")
        }
    }

    /// A panic in a command is reported as an internal error and the session
    /// goes on: the editor keeps its Agda process.
    #[test]
    fn a_panicking_command_does_not_end_the_session() {
        let script = concat!(
            "IOTCM \"F.agda\" None Indirect (Cmd_load \"F.agda\" [])\n",
            "IOTCM \"F.agda\" None Indirect Cmd_show_version\n",
        );
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(script.as_bytes().to_vec());
        let outcome =
            repl(&mut session, &mut Emacs::default(), &mut PanickingLoader, &mut input, &mut out, false).unwrap();
        let out = String::from_utf8(out).unwrap();
        delete_highlighting_temp_files(&out);
        assert_eq!(outcome, Outcome::Done);
        assert!(out.contains("Internal error: Cmd_load crashed"), "{out}");
        assert!(out.contains("index out of bounds: the len is 0 but the index is 1"), "{out}");
        assert!(out.contains("Agda version 2.9.0"), "{out}");
        assert!(session.loaded.is_none());
    }

    /// Under `--interaction-exit-on-error` a panic is never a verdict.
    #[test]
    fn exit_on_error_never_turns_a_panic_into_a_verdict() {
        let (outcome, _) = run_exiting("IOTCM \"F.agda\" None Indirect (Cmd_load \"F.agda\" [])\n", &mut PanickingLoader);
        assert_eq!(outcome, Outcome::Unimplemented);
    }

    /// Runs `script` with exit-on-error set; the outcome and the transcript.
    fn run_exiting(script: &str, loader: &mut dyn FileLoader) -> (Outcome, String) {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(script.as_bytes().to_vec());
        let outcome =
            repl(&mut session, &mut Emacs::default(), loader, &mut input, &mut out, true).unwrap();
        let out = String::from_utf8(out).unwrap();
        delete_highlighting_temp_files(&out);
        (outcome, out)
    }

    #[test]
    fn exit_on_error_exits_after_handle_err_prints_its_transcript() {
        let script = concat!(
            "IOTCM \"F.agda\" None Indirect (Cmd_load \"F.agda\" [])\n",
            "IOTCM \"F.agda\" None Indirect Cmd_show_version\n",
        );
        let (outcome, out) = run_exiting(script, &mut RejectingLoader);
        assert_eq!(outcome, Outcome::TCMError);
        // `handleErr` printed the error and its status line, then the
        // transcript of its own `ExitFailure 42`, and exited before the
        // second command was read.
        assert!(out.contains("Not in scope: x"));
        let tail: Vec<&str> = out.lines().rev().take(3).collect();
        assert_eq!(
            tail,
            [
                r#"(agda2-status-action "")"#,
                "(agda2-highlight-add-annotations 'nil)",
                r#"(agda2-info-action "*Error*" "ExitFailure 42" nil)"#,
            ]
        );
        assert!(!out.contains("Agda version"));
    }

    #[test]
    fn exit_on_error_never_turns_a_refusal_into_a_verdict() {
        let script = concat!(
            "IOTCM \"F.agda\" None Indirect (Cmd_load \"F.agda\" [])\n",
            "IOTCM \"F.agda\" None Indirect Cmd_show_version\n",
        );
        let (outcome, out) = run_exiting(script, &mut NoLoader);
        assert_eq!(outcome, Outcome::Unimplemented);
        assert!(!out.contains("Agda version"));
    }

    #[test]
    fn exit_on_error_keeps_going_after_a_command_that_succeeds() {
        let (outcome, out) =
            run_exiting("IOTCM \"F.agda\" None Indirect Cmd_show_version\n", &mut NoLoader);
        assert_eq!(outcome, Outcome::Done);
        assert!(out.contains("Agda version 2.9.0"));
    }

    #[test]
    fn exit_ends_the_session_with_a_done_exiting_response() {
        // `Cmd_exit` is not `independent`, so upstream loads the file first —
        // and so does this port, which is why the load's "unimplemented"
        // report comes first.  The session still ends, exactly as upstream's
        // `maybeAbort` ends it whether or not the command succeeded.
        let out = filtered(r#"IOTCM "F.agda" None Indirect Cmd_exit"#);
        assert_eq!(out.last().map(String::as_str), Some("(agda2-exit-done)"));
    }

    #[test]
    fn end_of_input_ends_the_session() {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(Vec::new());
        assert_eq!(
            repl(&mut session, &mut Emacs::default(), &mut NoLoader, &mut input, &mut out, false).unwrap(),
            Outcome::Done
        );
        assert_eq!(String::from_utf8(out).unwrap(), "Agda2> ");
    }

    #[test]
    fn a_type_checker_command_answers_with_an_explicit_error_never_a_guess() {
        let out = filtered(r#"IOTCM "F.agda" None Indirect (Cmd_load "F.agda" [])"#);
        // `cmd_load'`'s prologue, then `handleErr`'s error transcript.
        assert_eq!(out[0], r#"(agda2-status-action "")"#);
        assert_eq!(out[1], r#"(agda2-info-action "*Type-checking*" "" nil)"#);
        assert_eq!(out[2], "(agda2-highlight-clear)");
        assert!(out[3].starts_with(
            r#"(agda2-info-action "*Error*" "Cmd_load is not implemented in this port of Agda"#
        ));
        // Crucially: no goal list, and the status never becomes "Checked".
        assert!(!out.iter().any(|l| l.contains("agda2-goals-action")));
        assert!(!out.iter().any(|l| l.contains("Checked")));
    }

    #[test]
    fn the_json_frontend_answers_the_same_commands() {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(
            br#"IOTCM "F.agda" None Indirect Cmd_show_version"#.to_vec(),
        );
        repl(&mut session, &mut Json::default(), &mut NoLoader, &mut input, &mut out, false).unwrap();
        let s = String::from_utf8(out).unwrap().replace("JSON> ", "");
        let lines: Vec<&str> = s.lines().filter(|l| !l.is_empty()).collect();
        assert_eq!(
            lines,
            [
                r#"{"kind":"Status","status":{"checked":false,"showImplicitArguments":false,"showIrrelevantArguments":false}}"#,
                r#"{"info":{"kind":"Version","version":"2.9.0"},"kind":"DisplayInfo"}"#,
            ]
        );
    }

    #[test]
    fn a_non_independent_command_loads_the_file_first_even_when_it_needs_nothing() {
        // `ToggleImplicitArgs` needs nothing, but it is not `independent`, so
        // upstream loads the file before running it.  This port reports the
        // load it cannot do rather than quietly skipping it — the flag is
        // *not* toggled, and the status line still reads empty.
        let out = filtered(r#"IOTCM "F.agda" None Indirect ToggleImplicitArgs"#);
        assert_eq!(out[0], r#"(agda2-status-action "")"#);
        assert!(out.iter().any(|l| l.contains("Cmd_load is not implemented")));
        // The status line at the end still reports the flag as unset, because
        // the command never ran.
        assert_eq!(out[out.len() - 1], r#"(agda2-status-action "")"#);
    }

    #[test]
    fn token_highlighting_runs_end_to_end_through_the_repl() {
        let dir = std::env::temp_dir().join(format!("ragda-ix-repl-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("T.agda");
        std::fs::write(&file, "module T where\nf = ?\n").unwrap();
        let script = format!(
            r#"IOTCM "{p}" NonInteractive Direct (Cmd_tokenHighlighting "{p}" Keep)"#,
            p = file.to_string_lossy()
        );
        let out = filtered(&script);
        assert_eq!(out.len(), 1);
        assert!(out[0].starts_with("(agda2-highlight-add-annotations 'remove"));
        assert!(out[0].contains("(keyword)"));
        assert!(out[0].contains("(hole)"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_temp_file_writer_round_trips() {
        let p = write_to_temp_file("(nil (1 4 (keyword) t))").unwrap();
        assert_eq!(
            std::fs::read_to_string(&p).unwrap(),
            "(nil (1 4 (keyword) t))"
        );
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn read_command_reports_trailing_junk_the_way_upstream_does() {
        let mut input =
            std::io::Cursor::new(b"IOTCM \"F.agda\" None Indirect Cmd_exit junk\n".to_vec());
        match read_command(&mut input).unwrap() {
            Command::Error(e) => assert_eq!(e, "not consumed: junk"),
            _ => panic!("expected an error"),
        }
    }
}
