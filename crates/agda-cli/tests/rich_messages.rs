#![forbid(unsafe_code)]
//! ragda's `--rich-messages` (`docs/rich-messages.md`) over
//! `ragda --interaction`: off, nothing of it shows; on, the info buffer's
//! terms carry their kinds and binding sites, type mismatches are
//! pinpointed and goal listings are in marked sections.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

const PRELUDE: &str = "data Nat : Set where\n  zero : Nat\n  suc  : Nat → Nat\n\n\
postulate\n  Vec : Set → Nat → Set\n  P : Nat → Set\n  A B : Set\n  F : Set → Set → Set\n\n\
data _≡_ {A : Set} (x : A) : A → Set where\n  refl : x ≡ x\n\n\
plus : Nat → Nat → Nat\nplus zero n = n\nplus (suc m) n = suc (plus m n)\n";

struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("ragda-rich-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        Dir(dir)
    }

    fn file(&self, module: &str, body: &str) -> String {
        let p = self.0.join(format!("{module}.agda"));
        std::fs::write(&p, format!("module {module} where\n\n{PRELUDE}\n{body}")).expect("temp file");
        p.to_string_lossy().into_owned()
    }

    /// The commands (with `@F` the file) in one session; the transcript.
    fn session(&self, file: &str, rich: bool, cmds: &[&str]) -> String {
        let mut args = vec!["--interaction"];
        if rich {
            args.push("--rich-messages");
        }
        let mut child = Command::new(RAGDA)
            .args(&args)
            .current_dir(&self.0)
            .env("RAGDA_IFACE_DIR", self.0.join("_build"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("the binary under test should be runnable");
        let mut input = String::new();
        for c in cmds {
            input.push_str(&format!("IOTCM \"{file}\" NonInteractive Direct {}\n", c.replace("@F", file)));
        }
        child.stdin.take().expect("stdin").write_all(input.as_bytes()).expect("write");
        let out = child.wait_with_output().expect("the session should end");
        String::from_utf8(out.stdout).expect("utf-8")
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The `agda2-info-action` line for `buffer`.
fn info<'a>(out: &'a str, buffer: &str) -> &'a str {
    out.lines()
        .filter(|l| l.contains(&format!("(agda2-info-action \"{buffer}\"")))
        .last()
        .unwrap_or_else(|| panic!("no {buffer} in\n{out}"))
}

const LOAD: &str = "(Cmd_load \"@F\" [\"--no-libraries\"])";

#[test]
fn a_mismatch_is_pinpointed_only_when_asked() {
    // Not "mismatch": the directory is in every path the transcript prints.
    let d = Dir::new("pinpoint");
    let f = d.file("M", "k : (F A (Nat → B) → Nat) → F A (Nat → A) → Nat\nk f x = f x\n");
    let plain = d.session(&f, false, &[LOAD]);
    let e = info(&plain, "*Error*");
    assert!(e.contains("The types\\n  A\\nand\\n  B\\nare not equal\\nwhen checking"), "{e}");
    assert!(!e.contains("mismatch") && !e.contains("Expected"), "{e}");
    let rich = d.session(&f, true, &[LOAD]);
    let e = info(&rich, "*Error*");
    // agda's sentence first, then the two sides aligned.
    assert!(
        e.contains("[UnequalTypes]\\nThe types\\n  A\\nand\\n  B\\nare not equal\\nExpected: B\\nActual:   A\\nwhen checking"),
        "{e}"
    );
    assert!(e.contains("(mismatch postulate)"), "{e}");
    assert!(e.contains("(section) t \"Expected\""), "{e}");
}

#[test]
#[ignore = "this UnequalTerms body is not rendered yet (header only, in both modes); needs a mismatch case whose body ragda renders"]
fn a_differing_argument_is_named() {
    let d = Dir::new("argument");
    // Comparing `idh {x = ⦃ x : A ⦄ → B x}` with `idh {x = (x : A) → B x}`:
    // agda reports the whole terms; the difference is in the hidden
    // argument `x`.
    let f = d.file(
        "N",
        "postulate\n  idh : ∀ {l} {A : Set l} {x : A} → Set\n  Q : A → Set\n\n\
f : idh {x = ⦃ x : A ⦄ → Q x} → idh {x = (x : A) → Q x}\nf x = x\n",
    );
    let rich = d.session(&f, true, &[LOAD]);
    let e = info(&rich, "*Error*");
    assert!(e.contains("They differ in the hidden argument x of idh."), "{e}");
    assert!(e.contains("mismatch"), "{e}");
}

#[test]
fn goals_are_highlighted_and_sectioned_only_when_asked() {
    let d = Dir::new("goals");
    let f = d.file(
        "G",
        "g : (n : Nat) → P (plus n zero) → plus n zero ≡ n\ng n p = {!!}\n",
    );
    let cmds = [LOAD, "(Cmd_goal_type_context Normalised 0 noRange \"\")"];
    let plain = d.session(&f, false, &cmds);
    for b in ["*All Goals*", "*Goal type etc.*"] {
        let t = info(&plain, b);
        assert!(!t.contains("(section)") && !t.contains("(datatype)"), "{t}");
    }
    assert!(info(&plain, "*All Goals*").starts_with("(agda2-info-action \"*All Goals*\" \"?0 : "));
    let rich = d.session(&f, true, &cmds);
    let all = info(&rich, "*All Goals*");
    assert!(all.contains("\"———— Goals ————"), "{all}");
    assert!(all.contains("(section) t \"Goals\""), "{all}");
    assert!(all.contains("(hole)"), "{all}");
    // `_≡_` is a datatype (agda prints every defined name as a function).
    assert!(all.contains("(datatype operator)"), "{all}");
    let g = info(&rich, "*Goal type etc.*");
    assert!(g.contains("(section) t \"Goal\""), "{g}");
    assert!(g.contains("(section) t \"Context\""), "{g}");
    // The context's names are bound variables with their binding sites.
    assert!(g.contains("\\np : P (plus n zero)\\nn : Nat"), "{g}");
    assert!(g.contains("(bound) nil nil (\""), "{g}");
    assert!(g.contains("(postulate)"), "{g}");
}
