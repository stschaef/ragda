#![forbid(unsafe_code)]
//! `Cmd_load_highlighting_info`, which the Emacs mode sends for every buffer
//! it opens, against a live `ragda --interaction` session: upstream answers
//! with a module's `iHighlighting` when the last load visited the module and
//! the file is unchanged since, and with nothing (no error) otherwise.
//! Expected transcripts were taken from agda 2.9.0.

use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

const C: &str = "module C where\n\ndata U : Set where\n  u : U\n";
const B: &str = "module B where\n\nopen import C\n\ndata N : Set where\n  z : N\n\nf : U -> N\nf u = z\n";
const A: &str = "module A where\n\nopen import B\n\nx : N\nx = z\n";
const A_BROKEN: &str = "module A where\n\nopen import B\n\nx : N\nx = N\n";

struct Project {
    dir: PathBuf,
}

impl Project {
    fn new(tag: &str) -> Project {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("ragda-lhi-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        let p = Project { dir };
        p.write("A.agda", A);
        p.write("B.agda", B);
        p.write("C.agda", C);
        p
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).expect("temp file");
    }

    fn path(&self, name: &str) -> String {
        self.dir.join(name).to_string_lossy().into_owned()
    }

    fn session(&self) -> Session {
        let mut child = Command::new(RAGDA)
            .arg("--interaction")
            .current_dir(&self.dir)
            .env("RAGDA_IFACE_DIR", self.dir.join("_build"))
            .env("TMPDIR", &self.dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("the binary under test should be runnable");
        let mut s = Session { child: Some(child.stdin.take().map(|i| (i, child)).expect("piped stdin")) };
        s.until_prompt();
        s
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

struct Session {
    child: Option<(std::process::ChildStdin, Child)>,
}

impl Session {
    /// The output up to the next `Agda2> ` prompt.
    fn until_prompt(&mut self) -> String {
        let (_, child) = self.child.as_mut().expect("live session");
        let out = child.stdout.as_mut().expect("piped stdout");
        let mut buf = Vec::new();
        let mut byte = [0u8];
        while !buf.ends_with(b"Agda2> ") {
            if out.read(&mut byte).expect("reading the session") == 0 {
                break;
            }
            buf.push(byte[0]);
        }
        String::from_utf8_lossy(&buf).into_owned()
    }

    fn send(&mut self, file: &str, cmd: &str) -> String {
        let (stdin, _) = self.child.as_mut().expect("live session");
        writeln!(stdin, "IOTCM \"{file}\" NonInteractive Direct ({cmd})").expect("writing a command");
        stdin.flush().expect("flushing");
        self.until_prompt()
    }

    fn load(&mut self, file: &str) -> String {
        self.send(file, &format!("Cmd_load \"{file}\" []"))
    }

    fn highlighting_info(&mut self, file: &str) -> String {
        self.send(file, &format!("Cmd_load_highlighting_info \"{file}\""))
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        if let Some((stdin, mut child)) = self.child.take() {
            drop(stdin);
            let _ = child.wait();
        }
    }
}

/// The answer is the module's highlighting, starting with its header.
fn highlights(out: &str, file: &str) -> bool {
    out.contains(&format!("(agda2-highlight-add-annotations 'nil '(1 7 (keyword) t) '(8 9 (module) nil nil (\"{file}\" . 1))"))
}

/// The answer is the status line and nothing else.
fn nothing(out: &str) -> bool {
    !out.contains("agda2-highlight") && !out.contains("*Error*")
}

#[test]
fn the_imports_of_the_last_load_are_highlighted_cold_and_warm() {
    let p = Project::new("imports");
    let (a, b, c) = (p.path("A.agda"), p.path("B.agda"), p.path("C.agda"));
    // Cold: no interfaces.  Warm: the load and the imports answered from
    // the interfaces the first session wrote.
    for round in ["cold", "warm"] {
        let mut s = p.session();
        let out = s.load(&a);
        assert!(!out.contains("*Error*"), "{round}: {out}");
        for f in [&b, &c, &b, &a] {
            let out = s.highlighting_info(f);
            assert!(highlights(&out, f), "{round}: {f}: {out}");
            assert!(!out.contains("*Error*"), "{round}: {f}: {out}");
        }
        // A file the load did not visit.
        let out = s.highlighting_info(&p.path("Unrelated.agda"));
        assert!(nothing(&out), "{round}: {out}");
    }
}

#[test]
fn an_import_changed_since_the_load_gets_nothing() {
    let p = Project::new("changed");
    let (a, b) = (p.path("A.agda"), p.path("B.agda"));
    let mut s = p.session();
    s.load(&a);
    p.write("B.agda", &format!("{B}-- changed\n"));
    let out = s.highlighting_info(&b);
    assert!(nothing(&out), "{out}");
}

/// `handleCommand` restores the state from before a failed command: the
/// visited modules are the previous load's.
#[test]
fn a_failed_load_leaves_the_previous_loads_modules_visited() {
    let p = Project::new("failed");
    let (a, b) = (p.path("A.agda"), p.path("B.agda"));

    // A fresh session: nothing visited.
    p.write("A.agda", A_BROKEN);
    let mut s = p.session();
    s.load(&a);
    for f in [&a, &b] {
        let out = s.highlighting_info(f);
        assert!(nothing(&out), "{f}: {out}");
    }
    drop(s);

    // After a load that succeeded: its imports still answer; the main
    // module, changed since, does not.
    p.write("A.agda", A);
    let mut s = p.session();
    s.load(&a);
    p.write("A.agda", A_BROKEN);
    s.load(&a);
    let out = s.highlighting_info(&b);
    assert!(highlights(&out, &b), "{out}");
    let out = s.highlighting_info(&a);
    assert!(nothing(&out), "{out}");
}
