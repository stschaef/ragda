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
//! * `optExitOnError` is honoured by returning [`Outcome::CommandError`]
//!   rather than calling `exitWith`; the caller owns the process.

use crate::interaction::base::{parse_iotcm, Command, Interaction, ParsedIotcm};
use crate::interaction::emacs_top::lispify_response;
use crate::interaction::interaction_top::{FileLoader, Session};
use crate::interaction::json_top::jsonify_response;
use crate::interaction::response::Response;
use agda_syntax::common::pretty::pretty_show;
use std::io::{BufRead, Write};

/// How a frontend turns a [`Response`] into a line of output.
pub trait Frontend {
    /// The prompt written before each command is read.
    fn prompt(&self) -> &str;
    /// One response, as one line (without the trailing newline).
    fn render(&mut self, r: &Response) -> std::io::Result<String>;
}

/// `mimicGHCi`'s encoder: elisp.
#[derive(Debug, Default)]
pub struct Emacs;

impl Frontend for Emacs {
    fn prompt(&self) -> &str {
        "Agda2> "
    }
    fn render(&mut self, r: &Response) -> std::io::Result<String> {
        let mut w = write_to_temp_file;
        Ok(pretty_show(&lispify_response(r, &mut w)?))
    }
}

/// `jsonREPL`'s encoder: JSON.
#[derive(Debug, Default)]
pub struct Json;

impl Frontend for Json {
    fn prompt(&self) -> &str {
        "JSON> "
    }
    fn render(&mut self, r: &Response) -> std::io::Result<String> {
        let mut w = write_to_temp_file;
        jsonify_response(r, &mut w)
    }
}

/// Why the loop stopped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// End of input, or `Cmd_exit`.
    Done,
    /// A command line could not be read, and `--exit-on-error` was set.
    CommandError,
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

        let responses = match session.run_interaction(&iotcm, loader) {
            Ok(rs) => rs,
            Err(u) => u.into_responses(session.status()),
        };
        for r in &responses {
            writeln!(output, "{}", frontend.render(r)?)?;
        }

        if is_exit {
            writeln!(output, "{}", frontend.render(&Response::Resp_DoneExiting)?)?;
            return Ok(Outcome::Done);
        }
    }
}

/// `mimicGHCi`: the Emacs frontend on stdin/stdout.
pub fn mimic_ghci(
    session: &mut Session,
    loader: &mut dyn FileLoader,
    exit_on_error: bool,
) -> std::io::Result<Outcome> {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    repl(
        session,
        &mut Emacs,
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
    repl(
        session,
        &mut Json,
        loader,
        &mut stdin.lock(),
        &mut stdout.lock(),
        exit_on_error,
    )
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::interaction_top::NoLoader;

    fn run(script: &str) -> String {
        let mut session = Session::new("2.9.0");
        let mut out: Vec<u8> = Vec::new();
        let mut input = std::io::Cursor::new(script.as_bytes().to_vec());
        repl(&mut session, &mut Emacs, &mut NoLoader, &mut input, &mut out, false).unwrap();
        String::from_utf8(out).unwrap()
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
            repl(&mut session, &mut Emacs, &mut NoLoader, &mut input, &mut out, true).unwrap();
        assert_eq!(outcome, Outcome::CommandError);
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
            repl(&mut session, &mut Emacs, &mut NoLoader, &mut input, &mut out, false).unwrap(),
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
        repl(&mut session, &mut Json, &mut NoLoader, &mut input, &mut out, false).unwrap();
        let s = String::from_utf8(out).unwrap().replace("JSON> ", "");
        let lines: Vec<&str> = s.lines().filter(|l| !l.is_empty()).collect();
        assert_eq!(
            lines,
            [
                r#"{"kind":"Status","status":{"showImplicitArguments":false,"showIrrelevantArguments":false,"checked":false}}"#,
                r#"{"kind":"DisplayInfo","info":{"kind":"Version","version":"2.9.0"}}"#,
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
