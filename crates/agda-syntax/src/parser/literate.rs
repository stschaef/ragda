//! Mirrors `Agda.Syntax.Parser.Literate`.
//!
//! A literate Agda file interleaves Agda source with prose in some host
//! format (LaTeX, Markdown, reStructuredText, Org, Typst, or — in this
//! checkout of Agda — the Forester tree format). Before the file reaches the
//! lexer it is split into [`Layer`]s tagging each stretch of the file as
//! [`LayerRole::Code`], [`LayerRole::Markup`] (the fence/marker syntax
//! itself) or [`LayerRole::Comment`] (everything else), and [`illiterate`]
//! then blanks out everything but the code, character-for-character, so
//! that positions in the blanked string are positions in the *original*
//! file. That is the entire point of the module: a `.lagda.md` file whose
//! fenced code block starts on line 7 must have its code layer's interval
//! start at line 7, so that a later type error points there and not at
//! line 1. Every processor below is built to preserve that correspondence
//! exactly, and the tests check it directly.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream matches each line against a handful of `Text.Regex.TDFA`
//!   regular expressions (POSIX leftmost-longest semantics, with explicit
//!   `` \` ``/`` \' `` anchors). This workspace does not vendor a regex
//!   engine (none of `agda-syntax`'s dependencies provide one, and adding
//!   one is outside the files this port owns), so each processor below is a
//!   small hand-written recognizer for its one fixed pattern instead of a
//!   general regex evaluated against a pattern string. The recognizers do
//!   implement POSIX semantics rather than approximate them: where a pattern
//!   admits several splits, the one maximising the earliest capture group
//!   wins, which is why [`find_percent_guarded_marker`] returns the *last*
//!   `` \begin{code} `` on a line and `md_begin` the *last* `` ``` ``.
//!   Character classes are POSIX classes as `Text.Regex.TDFA` defines them
//!   ([`is_posix_space`], [`is_posix_blank`]) and not Unicode ones.
//!   Every processor is checked against Agda 2.9.0's own `Literate.hs`,
//!   layer by layer and position by position, over Agda's `test/` literate
//!   corpus, the 708 `.lagda.md` files of the 1lab development, and a
//!   generated corpus of adversarial marker lines.
//! * Upstream's per-format scanners (`tex`, `code`, `md`, `rst`, ...) are
//!   mutually recursive functions over the list of remaining lines, relying
//!   on GHC turning list-corecursion into a lazily-forced stream. A literal
//!   translation would recurse once per input line, i.e. proportionally to
//!   file length, and blow the Rust call stack on a large literate file
//!   without ever being asked to force more than a bounded lookahead. Each
//!   processor here is instead an explicit state machine driven by a `while`
//!   loop, which is `O(1)` stack regardless of input size — the "bound the
//!   peak, no unbounded recursion on user-controlled depth" rule in
//!   `PORTING.md`.
//! * `Processor` is kept as a bare `fn(Position, &str) -> Layers`, matching
//!   the upstream type alias `PositionWithoutFile -> String -> [Layer]`
//!   literally. Upstream's `literateMd :: Bool -> Processor` supplies the
//!   `Bool` by partial application, which a bare Rust `fn` pointer cannot
//!   close over; [`literate_md`] therefore takes the flag as an explicit
//!   first argument (so its signature still reads as the curried Haskell
//!   type, argument for argument), and two private monomorphic wrappers
//!   (`literate_md_default`, `literate_md_agda_only`) adapt it to the
//!   `Processor` shape for [`literate_processors`]'s table — the only place
//!   that needs the partial application upstream had for free.
//! * `illiterate` preserves *character* offsets, not byte offsets: `bleach`
//!   maps one character to one character, so a multi-byte character in prose
//!   becomes a single space.  That is what upstream does, and it is the right
//!   thing, because `Position` counts characters.
//! * Forester's literate format (`.lagda.tree`, marked by `` \agda{ ``/`}`)
//!   is present in the upstream `Literate.hs` this was ported from (checked
//!   against `~/agda`) and is ported here as `literate_tree`, kept private:
//!   upstream does not export `literateTree` either, only wires it into
//!   `literateProcessors`.

use crate::common::FileType;
use crate::position::{HasRange, Interval, Position, Range};

/* -------------------------------------------------------------------------- */
/* Layers                                                                     */
/* -------------------------------------------------------------------------- */

/// The role a stretch of a literate file plays. `LayerRole`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayerRole {
    /// Host-format syntax: a fence, `\begin{code}`/`\end{code}`, `::`, ...
    Markup,
    /// Prose, in the host format.
    Comment,
    /// Agda source.
    Code,
}

use LayerRole::{Code, Comment, Markup};

/// A maximal run of characters in a file playing the same [`LayerRole`].
///
/// `Layer`. Field names drop the `layer` prefix of the Haskell record
/// (`layerRole` -> `role`, `layerContent` -> `content`), per the crate's
/// naming convention; `interval` had no prefix to drop.
#[derive(Clone, Debug)]
pub struct Layer {
    pub role: LayerRole,
    pub interval: Interval,
    pub content: String,
}

/// A sequence of contiguous layers covering a whole file. `Layers`.
pub type Layers = Vec<Layer>;

impl HasRange for Layer {
    /// `getRangeWithoutFile` via the `HasRangeWithoutFile Layer` instance:
    /// delegates to the interval, with no file attached (matching
    /// [`HasRange for Interval`](crate::position::Interval)).
    fn range(&self) -> Range {
        self.interval.range()
    }
}

/// Does this role correspond to Agda code? `isCode`.
pub fn is_code(role: LayerRole) -> bool {
    matches!(role, Code)
}

/// Does this layer contain Agda code? `isCodeLayer`.
pub fn is_code_layer(layer: &Layer) -> bool {
    is_code(layer.role)
}

/// The canonical decomposition of an empty literate file: one empty
/// [`Markup`] layer at `pos`. `emptyLiterate`.
fn empty_literate(pos: Position) -> Layers {
    vec![Layer {
        role: Markup,
        interval: Interval::new(pos, pos),
        content: String::new(),
    }]
}

/// Annotate a sequence of `(role, text)` tokens with position information.
/// `mkLayers`.
///
/// Tokens with empty text are dropped (they contribute no position advance
/// either way).  The Haskell recursion bottoms out at
/// `mkLayers pos [] = emptyLiterate pos`, and it reaches that case for
/// *every* input — not just the empty one — so the result always ends in a
/// zero-width [`Markup`] layer at the end-of-file position, and the empty
/// file is just the degenerate case where that layer is the only one.  That
/// final layer is observable: `parseLiterateWithComments` turns every
/// non-code layer into a `TokMarkup`/`TokTeX` token, so dropping it would
/// drop a token from the stream the LaTeX and HTML backends consume (and
/// from `--dump-literate`).
fn mk_layers(pos: Position, tokens: Vec<(LayerRole, String)>) -> Layers {
    let mut out = Vec::with_capacity(tokens.len() + 1);
    let mut cur = pos;
    for (role, content) in tokens {
        if content.is_empty() {
            continue;
        }
        let next = cur.move_by_str(&content);
        out.push(Layer {
            role,
            interval: Interval::new(cur, next),
            content,
        });
        cur = next;
    }
    out.extend(empty_literate(cur));
    out
}

/// Flatten a sequence of layers into one role/character stream.
/// `atomizeLayers`.
pub fn atomize_layers(layers: &[Layer]) -> Vec<(LayerRole, char)> {
    layers
        .iter()
        .flat_map(|l| l.content.chars().map(move |c| (l.role, c)))
        .collect()
}

/// The type of a literate preprocessor. `Processor`.
///
/// Invariants (upstream, as a comment — not machine-checked there either):
/// for `f : Processor`, `f(pos, s)` is never empty, and concatenating the
/// `content` of every layer it returns reconstructs `s` exactly. See
/// [`tests::processor_invariants`].
pub type Processor = fn(Position, &str) -> Layers;

/* -------------------------------------------------------------------------- */
/* Shared line-splitting and character-class helpers                         */
/* -------------------------------------------------------------------------- */

/// Split off the first line of `s`, newline included when there is one.
/// Returns `None` exactly when `s` is empty. `caseLine`.
fn split_line(s: &str) -> Option<(&str, &str)> {
    if s.is_empty() {
        return None;
    }
    match s.find('\n') {
        Some(i) => Some((&s[..=i], &s[i + 1..])),
        None => Some((s, "")),
    }
}

/// Haskell's `Data.Char.isSpace`.
///
/// GHC's `isSpace` is `' '`, `\t\n\v\f\r`, `\xa0`, or — above `\x377` —
/// general category `Space` (`Zs`).  Rust's `char::is_whitespace` is the
/// Unicode `White_Space` property, which is the same set *plus* `U+0085`
/// (NEL, category `Cc`), `U+2028` (`Zl`) and `U+2029` (`Zp`).  Those three
/// are the only difference, and they are excluded here, because `isSpace`
/// decides whether an RST line counts as blank — and hence whether the code
/// block it sits in continues.  (Verified against Agda 2.9.0's own
/// `literateRsT` for every borderline code point: `U+0085`, `U+00A0`,
/// `U+000B`, `U+000C`, `U+180E`, `U+2007`, `U+200B`, `U+2028`, `U+3000`.)
fn is_space(c: char) -> bool {
    c.is_whitespace() && !matches!(c, '\u{85}' | '\u{2028}' | '\u{2029}')
}

/// A "blank" character: [`is_space`] other than newline. `isBlank`.
fn is_blank(c: char) -> bool {
    is_space(c) && c != '\n'
}

/// POSIX `[[:space:]]`, as `Text.Regex.TDFA` defines it: the six ASCII
/// characters `\t\n\v\f\r` and space, and nothing else.  This is *not*
/// [`is_space`] — every regex in the Haskell original uses the POSIX class,
/// so a non-breaking space after a `` ``` `` fence does not count as
/// trailing whitespace there and must not count here either.
fn is_posix_space(c: char) -> bool {
    matches!(c, '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' ')
}

/// POSIX `[[:blank:]]`, as `Text.Regex.TDFA` defines it: tab and space only.
/// Used for the indentation `\end{code}` (and Forester's `}`) is allowed to
/// carry.
fn is_posix_blank(c: char) -> bool {
    matches!(c, '\t' | ' ')
}

/// The maximal prefix of `line` made up of characters satisfying `pred`.
fn leading_run(line: &str, pred: fn(char) -> bool) -> &str {
    let end = line.find(|c: char| !pred(c)).unwrap_or(line.len());
    &line[..end]
}

/// Replace everything but whitespace-other-than-tab with a space, one
/// character for one character so that string length (and hence position)
/// is preserved. `bleach`.
fn bleach(s: &str) -> String {
    s.chars()
        .map(|c| if is_space(c) && c != '\t' { c } else { ' ' })
        .collect()
}

/// Blank the non-code parts of a decomposed file, preserving the position of
/// every character belonging to code. `illiterate`.
pub fn illiterate(layers: &[Layer]) -> String {
    layers
        .iter()
        .map(|l| {
            if is_code(l.role) {
                l.content.clone()
            } else {
                bleach(&l.content)
            }
        })
        .collect()
}

/// Case-insensitive (ASCII) search for `needle` in `haystack`, returning the
/// leftmost byte offset. `needle` is assumed pure ASCII, which holds for
/// every marker searched for below; a byte-level match of an ASCII needle
/// can only start at a UTF-8 character boundary in `haystack`; other markers
/// are matched with `starts_with`/`strip_prefix`, which are correct for any
/// UTF-8 content.
fn find_ascii_ci(haystack: &str, needle: &str) -> Option<usize> {
    let (h, n) = (haystack.as_bytes(), needle.as_bytes());
    if n.is_empty() {
        return Some(0);
    }
    if h.len() < n.len() {
        return None;
    }
    (0..=h.len() - n.len()).find(|&i| h[i..i + n.len()].eq_ignore_ascii_case(n))
}

/* -------------------------------------------------------------------------- */
/* LaTeX-shaped formats: literate TeX and literate Forester                  */
/* -------------------------------------------------------------------------- */

/// Find the occurrence of `marker` in `line` that upstream's
/// `(([^\%]|\\.)*)(marker[^\n]*)(\n)?` picks out, if any.
///
/// The prefix group is a sequence of atoms, each either a single character
/// that is neither `\` nor `%` or a backslash followed by any one character
/// (`[^\%]` is a POSIX bracket expression, in which `\` is an ordinary
/// character, so it excludes backslash as well as percent).  Scanning those
/// atoms left to right is deterministic, and gives the only positions at
/// which the marker may begin; a raw `%` — LaTeX's comment character — ends
/// the scan, because the rest of the line is commented out.
///
/// Of those positions the *last* is the answer, not the first: POSIX
/// leftmost-longest semantics maximise the earlier subexpression first, so
/// the prefix group is as long as possible.  On a line containing
/// `\begin{code}` twice, upstream therefore treats the first occurrence as
/// prose and opens the block at the second — `\b` is a legal escaped atom,
/// so the scan can step straight over it.  (Checked against Agda 2.9.0.)
///
/// Shared by `literateTeX` and `literateTree`, whose `r_begin`/`tree_begin`
/// have the same shape.
fn find_percent_guarded_marker(line: &str, marker: &str) -> Option<usize> {
    let mut consumed = 0usize;
    let mut best = None;
    loop {
        if line[consumed..].starts_with(marker) {
            best = Some(consumed);
        }
        let mut chars = line[consumed..].chars();
        let Some(c) = chars.next() else { return best };
        if c == '%' {
            return best;
        }
        let mut len = c.len_utf8();
        if c == '\\' {
            if let Some(c2) = chars.next() {
                len += c2.len_utf8();
            }
        }
        consumed += len;
    }
}

/// The tokenizer shared by literate TeX (`\begin{code}`/`\end{code}`) and
/// literate Forester (`\agda{`/`}`): both alternate between prose, scanning
/// for `begin_marker`, and code, scanning for `end_marker` at the start of a
/// line (leading blanks aside).
fn latex_style_tokens(
    mut s: &str,
    begin_marker: &str,
    end_marker: &str,
) -> Vec<(LayerRole, String)> {
    #[derive(Clone, Copy)]
    enum St {
        Prose,
        Code,
    }
    let mut out = Vec::new();
    let mut st = St::Prose;
    while let Some((line, rest)) = split_line(s) {
        match st {
            St::Prose => match find_percent_guarded_marker(line, begin_marker) {
                Some(at) => {
                    let pre = &line[..at];
                    let after = &line[at + begin_marker.len()..];
                    let (body, whitespace) = match after.strip_suffix('\n') {
                        Some(b) => (b, "\n"),
                        None => (after, ""),
                    };
                    out.push((Comment, pre.to_string()));
                    out.push((Markup, format!("{begin_marker}{body}")));
                    out.push((Code, whitespace.to_string()));
                    st = St::Code;
                }
                None => out.push((Comment, line.to_string())),
            },
            St::Code => {
                // `([[:blank:]]*)(end_marker)(.*)`: tab and space only.
                let blanks = leading_run(line, is_posix_blank);
                match line[blanks.len()..].strip_prefix(end_marker) {
                    Some(post) => {
                        out.push((Code, blanks.to_string()));
                        out.push((Markup, end_marker.to_string()));
                        out.push((Comment, post.to_string()));
                        st = St::Prose;
                    }
                    None => out.push((Code, line.to_string())),
                }
            }
        }
        s = rest;
    }
    out
}

/// Preprocessor for literate TeX (`.lagda`, `.lagda.tex`): code lives
/// between `\begin{code}` and `\end{code}`. `literateTeX`.
pub fn literate_tex(pos: Position, s: &str) -> Layers {
    mk_layers(pos, latex_style_tokens(s, "\\begin{code}", "\\end{code}"))
}

/// Preprocessor for literate Forester (`.lagda.tree`): code lives between
/// `\agda{` and the matching `}`. Not exported upstream either — see the
/// module docs. `literateTree`.
fn literate_tree(pos: Position, s: &str) -> Layers {
    mk_layers(pos, latex_style_tokens(s, "\\agda{", "}"))
}

/* -------------------------------------------------------------------------- */
/* Markdown / Typst (fenced code blocks)                                     */
/* -------------------------------------------------------------------------- */

/// Recognize an opening fence on a full line: optional leading text, then
/// (optional blanks,) `` ``` ``, an optional `agda` tag, then only
/// whitespace to the end of the line. Returns `(pre, markup, tag)`, `tag`
/// being `"agda"` or `""`. `md_begin`.
fn md_begin(line: &str) -> Option<(&str, String, &'static str)> {
    let at = line.rfind("```")?;
    let pre = &line[..at];
    let tail = &line[at + 3..];
    if let Some(after_agda) = tail.strip_prefix("agda") {
        if after_agda.chars().all(is_posix_space) {
            return Some((pre, format!("```agda{after_agda}"), "agda"));
        }
    }
    if tail.chars().all(is_posix_space) {
        return Some((pre, format!("```{tail}"), ""));
    }
    None
}

/// Recognize a fence with any other language tag, e.g. `` ```python ``:
/// optional leading blanks, `` ``` ``, `[a-zA-Z0-9-]*`, optional trailing
/// blanks, and nothing else on the line. `md_begin_other`.
fn md_begin_other(line: &str) -> bool {
    let blanks = leading_run(line, is_posix_space);
    let Some(after_fence) = line[blanks.len()..].strip_prefix("```") else {
        return false;
    };
    let tag_end = after_fence
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
        .unwrap_or(after_fence.len());
    after_fence[tag_end..].chars().all(is_posix_space)
}

/// Recognize a closing fence: optional leading whitespace, `` ``` ``,
/// optional trailing whitespace, nothing else on the line. `md_end`.
fn md_end(line: &str) -> bool {
    match line.trim_start_matches(is_posix_space).strip_prefix("```") {
        Some(rest) => rest.chars().all(is_posix_space),
        None => false,
    }
}

fn md_tokens(mut s: &str, only_agda_blocks: bool) -> Vec<(LayerRole, String)> {
    #[derive(Clone, Copy)]
    enum St {
        Prose,
        Code,
        CodeOther,
    }
    let mut out = Vec::new();
    let mut st = St::Prose;
    while let Some((line, rest)) = split_line(s) {
        match st {
            St::Prose => match md_begin(line) {
                Some((pre, markup, tag)) => {
                    out.push((Comment, pre.to_string()));
                    if only_agda_blocks && tag.is_empty() {
                        out.push((Comment, markup));
                        st = St::CodeOther;
                    } else {
                        out.push((Markup, markup));
                        st = St::Code;
                    }
                }
                None => {
                    out.push((Comment, line.to_string()));
                    if md_begin_other(line) {
                        st = St::CodeOther;
                    }
                }
            },
            St::Code => {
                if md_end(line) {
                    out.push((Markup, line.to_string()));
                    st = St::Prose;
                } else {
                    out.push((Code, line.to_string()));
                }
            }
            St::CodeOther => {
                out.push((Comment, line.to_string()));
                if md_end(line) {
                    st = St::Prose;
                }
            }
        }
        s = rest;
    }
    out
}

/// Preprocessor for literate Markdown (and, sharing Markdown's fence syntax,
/// literate Typst). `literateMd`.
///
/// `only_agda_blocks` mirrors upstream's `Bool`: when `true`, only
/// `` ```agda `` fences are Agda code; when `false` (Agda's default),
/// unmarked `` ``` `` fences are Agda code too.
pub fn literate_md(only_agda_blocks: bool, pos: Position, s: &str) -> Layers {
    mk_layers(pos, md_tokens(s, only_agda_blocks))
}

/// `literate_md(false, ..)`, monomorphized to fit [`Processor`]'s bare `fn`
/// shape — see the module docs.
fn literate_md_default(pos: Position, s: &str) -> Layers {
    literate_md(false, pos, s)
}

/// `literate_md(true, ..)`, monomorphized to fit [`Processor`]'s bare `fn`
/// shape — see the module docs.
fn literate_md_agda_only(pos: Position, s: &str) -> Layers {
    literate_md(true, pos, s)
}

/* -------------------------------------------------------------------------- */
/* reStructuredText                                                          */
/* -------------------------------------------------------------------------- */

/// Recognize an RST comment/directive line: optional leading whitespace,
/// `..`, then either nothing or a whitespace character. `r_comment`.
fn is_rst_comment(line: &str) -> bool {
    match line.trim_start_matches(is_posix_space).strip_prefix("..") {
        None => false,
        Some(rest) => rest.is_empty() || rest.chars().next().is_some_and(is_posix_space),
    }
}

/// Find the rightmost `::` in `line` such that everything after it to the
/// end of the line is whitespace, returning `(before, after)`. `r_code`.
fn match_rst_code_start(line: &str) -> Option<(&str, &str)> {
    let mut best = None;
    let mut from = 0;
    while let Some(rel) = line[from..].find("::") {
        let at = from + rel;
        let after = &line[at + 2..];
        if after.chars().all(is_posix_space) {
            best = Some(at);
        }
        from = at + 1;
    }
    best.map(|at| (&line[..at], &line[at + 2..]))
}

enum RstLineKind<'a> {
    NotCode,
    WholeLineMarkup,
    SplitMarkup(&'a str, &'a str),
}

/// `maybe_code`'s dispatch, factored out so it can be re-entered both from
/// the top-level scan and from the two block-terminated-early cases in
/// `code`/`indented`.
fn rst_line_kind(line: &str) -> RstLineKind<'_> {
    if is_rst_comment(line) {
        return RstLineKind::NotCode;
    }
    match match_rst_code_start(line) {
        None => RstLineKind::NotCode,
        Some((before, after)) => {
            // `maybe True isBlank $ lastMaybe before`: empty `before`, or a
            // blank last character, counts as blank.
            if before.chars().last().is_none_or(is_blank) {
                RstLineKind::WholeLineMarkup
            } else {
                RstLineKind::SplitMarkup(before, after)
            }
        }
    }
}

enum RstState {
    Prose,
    CodeSeek,
    Indented(String),
}

fn rst_dispatch_line(line: &str, out: &mut Vec<(LayerRole, String)>) -> RstState {
    match rst_line_kind(line) {
        RstLineKind::NotCode => {
            out.push((Comment, line.to_string()));
            RstState::Prose
        }
        RstLineKind::WholeLineMarkup => {
            out.push((Markup, line.to_string()));
            RstState::CodeSeek
        }
        RstLineKind::SplitMarkup(before, after) => {
            out.push((Comment, format!("{before}:")));
            out.push((Markup, format!(":{after}")));
            RstState::CodeSeek
        }
    }
}

fn rst_tokens(mut s: &str) -> Vec<(LayerRole, String)> {
    let mut out = Vec::new();
    let mut st = RstState::Prose;
    while let Some((line, rest)) = split_line(s) {
        st = match st {
            RstState::Prose => rst_dispatch_line(line, &mut out),
            RstState::CodeSeek => {
                // `all isSpace line` and `takeWhile isBlank line` here are
                // `Data.Char`'s predicates, not POSIX classes: RST is the one
                // format whose block structure is decided outside a regex.
                if line.chars().all(is_space) {
                    out.push((Markup, line.to_string()));
                    RstState::CodeSeek
                } else {
                    let blanks = leading_run(line, is_blank);
                    if blanks.is_empty() {
                        rst_dispatch_line(line, &mut out)
                    } else {
                        out.push((Code, line.to_string()));
                        RstState::Indented(blanks.to_string())
                    }
                }
            }
            RstState::Indented(ind) => {
                if line.chars().all(is_space) || line.starts_with(ind.as_str()) {
                    out.push((Code, line.to_string()));
                    RstState::Indented(ind)
                } else {
                    rst_dispatch_line(line, &mut out)
                }
            }
        };
        s = rest;
    }
    out
}

/// Preprocessor for literate reStructuredText: a paragraph ending in `::`
/// opens an indented literal block, whose indentation is fixed by its first
/// line. `literateRsT`.
pub fn literate_rst(pos: Position, s: &str) -> Layers {
    mk_layers(pos, rst_tokens(s))
}

/* -------------------------------------------------------------------------- */
/* Org mode                                                                  */
/* -------------------------------------------------------------------------- */

/// Does `line` contain, anywhere, case-insensitively, `#+begin_src agda2`
/// immediately followed by whitespace? `org_begin`.
fn org_begin(line: &str) -> bool {
    let marker = "#+begin_src agda2";
    let mut from = 0;
    while let Some(rel) = find_ascii_ci(&line[from..], marker) {
        let at = from + rel;
        if line[at + marker.len()..]
            .chars()
            .next()
            .is_some_and(is_posix_space)
        {
            return true;
        }
        from = at + 1;
    }
    false
}

/// Does `line`, after only leading whitespace, start with `#+end_src`
/// (case-insensitively)? `org_end`.
fn org_end(line: &str) -> bool {
    let trimmed = line.trim_start_matches(is_posix_space);
    let marker = "#+end_src";
    trimmed.len() >= marker.len()
        && trimmed.as_bytes()[..marker.len()].eq_ignore_ascii_case(marker.as_bytes())
}

fn org_tokens(mut s: &str) -> Vec<(LayerRole, String)> {
    #[derive(Clone, Copy)]
    enum St {
        Prose,
        Code,
    }
    let mut out = Vec::new();
    let mut st = St::Prose;
    while let Some((line, rest)) = split_line(s) {
        match st {
            St::Prose => {
                if org_begin(line) {
                    out.push((Markup, line.to_string()));
                    st = St::Code;
                } else {
                    out.push((Comment, line.to_string()));
                }
            }
            St::Code => {
                if org_end(line) {
                    out.push((Markup, line.to_string()));
                    st = St::Prose;
                } else {
                    out.push((Code, line.to_string()));
                }
            }
        }
        s = rest;
    }
    out
}

/// Preprocessor for literate Org mode: code lives inside a
/// `#+begin_src agda2` ... `#+end_src` block. `literateOrg`.
pub fn literate_org(pos: Position, s: &str) -> Layers {
    mk_layers(pos, org_tokens(s))
}

/* -------------------------------------------------------------------------- */
/* The extension/processor table                                             */
/* -------------------------------------------------------------------------- */

/// The valid extensions for literate Agda files, paired with their
/// preprocessor and the [`FileType`] used to select the eventual grammar.
/// `literateProcessors`.
///
/// `only_agda_blocks` controls, for the Markdown- and Typst-shaped formats,
/// whether an untagged `` ``` `` fence counts as Agda code (`false`, Agda's
/// default) or only an explicitly `` ```agda ``-tagged one does (`true`).
pub fn literate_processors(only_agda_blocks: bool) -> Vec<(String, (Processor, FileType))> {
    let md_processor: Processor = if only_agda_blocks {
        literate_md_agda_only
    } else {
        literate_md_default
    };
    vec![
        (
            ".lagda".to_string(),
            (literate_tex as Processor, FileType::TexFileType),
        ),
        (
            ".lagda.rst".to_string(),
            (literate_rst as Processor, FileType::RstFileType),
        ),
        (
            ".lagda.tex".to_string(),
            (literate_tex as Processor, FileType::TexFileType),
        ),
        (
            ".lagda.md".to_string(),
            (md_processor, FileType::MdFileType),
        ),
        (
            ".lagda.org".to_string(),
            (literate_org as Processor, FileType::OrgFileType),
        ),
        (
            ".lagda.tree".to_string(),
            (literate_tree as Processor, FileType::TreeFileType),
        ),
        // Typst shares Markdown's fenced-code-block syntax.
        (
            ".lagda.typ".to_string(),
            (md_processor, FileType::TypstFileType),
        ),
    ]
}

/// Weave the prose layers of a literate file back into its token stream, and
/// report every multi-line comment that swallowed some prose.
///
/// This is the body of `parseLiterateWithComments` from
/// `Agda.Syntax.Parser`:
///
/// ```haskell
/// parseLiterateWithComments :: LiterateParser [Token]
/// parseLiterateWithComments p f layers = do
///   (code, coh) <- parseLiterateWithoutComments p f layers
///   let literate = filter (not . isCodeLayer) layers
///   let (terms, overlaps) = interleaveRanges (map Left code) (map Right literate)
///   forM_ (map fst overlaps) $ \c ->
///     warning $ OverlappingTokensWarning { warnRange = f <$ getRangeWithoutFile c }
///   return . (,coh) . forMaybe terms $ \case
///       Left t                           -> Just t
///       Right (Layer Comment interval s) -> Just $ TokTeX    (f <$ interval, s)
///       Right (Layer Markup  interval s) -> Just $ TokMarkup (f <$ interval, s)
///       Right (Layer Code _ _)           -> Nothing
/// ```
///
/// `code` is the result of lexing [`illiterate`]d source with
/// `parseKeepComments = True`, so a `{- … -}` that opens in one code block and
/// closes in another is one `TokComment` whose interval spans the prose in
/// between.  That is exactly the overlap
/// [`interleave_ranges`](crate::position::interleave_ranges) finds, and the
/// warning it produces is `OverlappingTokensWarning`, which is a member of
/// `errorWarnings` — see `Agda.Interaction.Options.Warnings.errorWarnings` —
/// so it is fatal by default.  `test/Fail/{Md,RsT,TeX}SpanningComment` are the
/// three cases.
///
/// # Deviation from the Haskell original
///
/// Upstream this lives in `Agda.Syntax.Parser`, whose Rust counterpart
/// (`crate::parser`) is a wiring-only `mod.rs` this port's ownership rules
/// reserve for the coordinator; it is here instead, beside the [`Layer`] type
/// it consumes.  The public path is the only thing that differs.
///
/// Upstream also *runs* the code parser; here the caller passes the already
/// lexed token stream in, because the port's lexer entry point is the
/// caller's to choose (`parseFlags` and the initial `LexState` both vary) and
/// threading a parser through a `fn` pointer would buy nothing.  The `f <$`
/// re-attachment of the `SrcFile` is likewise the caller's: the port's
/// [`Interval`] carries no file at all, so there is nothing to overwrite.
///
/// Returns the woven token stream and the range of each overlapping token, in
/// source order — `map fst overlaps`, which is all the caller uses.
pub fn interleave_literate_tokens(
    code: Vec<crate::parser::tokens::Token>,
    layers: &[Layer],
) -> (Vec<crate::parser::tokens::Token>, Vec<Range>) {
    use crate::parser::tokens::Token;

    /// `Either Token Layer`, so that one [`interleave_ranges`] call can sort
    /// both.
    #[derive(Clone)]
    enum Item {
        Code(Token),
        Prose(Layer),
    }

    impl HasRange for Item {
        fn range(&self) -> Range {
            match self {
                Item::Code(t) => t.range(),
                Item::Prose(l) => l.range(),
            }
        }
    }

    // `map Left code` and `map Right (filter (not . isCodeLayer) layers)`.
    let xs: Vec<Item> = code.into_iter().map(Item::Code).collect();
    let ys: Vec<Item> = layers
        .iter()
        .filter(|l| !is_code_layer(l))
        .cloned()
        .map(Item::Prose)
        .collect();
    let (terms, overlaps) = crate::position::interleave_ranges(xs, ys);

    // `map fst overlaps`, and then `getRangeWithoutFile`.
    let warn_ranges = overlaps.into_iter().map(|(a, _)| a.range()).collect();

    let tokens = terms
        .into_iter()
        .filter_map(|i| match i {
            Item::Code(t) => Some(t),
            Item::Prose(l) => match l.role {
                Comment => Some(Token::TokTeX(l.interval, l.content)),
                Markup => Some(Token::TokMarkup(l.interval, l.content)),
                // Filtered out above; upstream keeps the arm all the same.
                Code => None,
            },
        })
        .collect();
    (tokens, warn_ranges)
}

/// The valid literate file extensions. `literateExts`.
pub fn literate_exts() -> Vec<String> {
    literate_processors(false)
        .into_iter()
        .map(|(ext, _)| ext)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code_layers<'a>(layers: &'a [Layer]) -> Vec<&'a Layer> {
        layers.iter().filter(|l| is_code_layer(l)).collect()
    }

    /// Every processor's contract, checked in full:
    ///
    /// * the layer list is never empty, and concatenating the contents
    ///   reconstructs the input exactly (the two invariants `Processor`
    ///   documents upstream);
    /// * every layer's interval is *exactly* the position of its content in
    ///   the original file — recomputed here from scratch by walking the
    ///   input — so that a diagnostic inside a code layer names the line it
    ///   really came from;
    /// * the decomposition ends in `mkLayers`' end-of-file sentinel;
    /// * `illiterate` is length-preserving and leaves every code character
    ///   at the byte offset it had in the original file.
    fn assert_processor_invariants(f: Processor, s: &str) -> Layers {
        let layers = f(Position::START, s);
        assert!(!layers.is_empty(), "processor produced no layers for {s:?}");
        let reconstructed: String = layers.iter().map(|l| l.content.as_str()).collect();
        assert_eq!(
            reconstructed, s,
            "layer contents do not reconstruct the input"
        );

        // Positions, recomputed independently of `mk_layers`.  Everything is
        // counted in `char`s, which is what `Position` counts.
        let chars: Vec<char> = s.chars().collect();
        let mut offset = 0usize;
        for l in &layers {
            let (line, col) = line_col_at(&chars, offset);
            assert_eq!(
                (
                    l.interval.start.line,
                    l.interval.start.col,
                    l.interval.start.pos
                ),
                (line, col, offset as u32 + 1),
                "wrong start for layer {l:?} at char {offset} of {s:?}"
            );
            let end_offset = offset + l.content.chars().count();
            let (end_line, end_col) = line_col_at(&chars, end_offset);
            assert_eq!(
                (l.interval.end.line, l.interval.end.col, l.interval.end.pos),
                (end_line, end_col, end_offset as u32 + 1),
                "wrong end for layer {l:?} at char {offset} of {s:?}"
            );
            offset = end_offset;
        }
        assert_eq!(offset, chars.len());

        let last = layers.last().unwrap();
        assert_eq!(last.role, Markup, "decomposition must end in Markup");
        assert!(last.content.is_empty(), "final layer must be empty");

        // `illiterate` is character-for-character: the blanked text has the
        // same length as the original and every code character sits at the
        // same offset, which is what makes a position in the blanked text a
        // position in the source file.
        let blanked: Vec<char> = illiterate(&layers).chars().collect();
        assert_eq!(
            blanked.len(),
            chars.len(),
            "illiterate changed the length of {s:?}"
        );
        let mut offset = 0usize;
        for l in &layers {
            let n = l.content.chars().count();
            if is_code_layer(l) {
                assert!(
                    blanked[offset..offset + n]
                        .iter()
                        .copied()
                        .eq(l.content.chars()),
                    "code moved in illiterate output for {s:?}"
                );
            } else {
                // Non-code keeps its newlines, so line numbers survive.
                assert!(
                    blanked[offset..offset + n]
                        .iter()
                        .zip(l.content.chars())
                        .all(|(&b, c)| if c == '\n' { b == '\n' } else { b != '\n' }),
                    "illiterate moved a newline for {s:?}"
                );
            }
            offset += n;
        }
        layers
    }

    /// The 1-based line and column of character offset `at`, counted the way
    /// `Position::move_by` counts.
    fn line_col_at(chars: &[char], at: usize) -> (u32, u32) {
        let (mut line, mut col) = (1u32, 1u32);
        for &c in &chars[..at] {
            if c == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }
        (line, col)
    }

    /// Inputs every processor is run over, including ones shaped for another
    /// format (a processor must still return a well-formed decomposition),
    /// markers in adversarial positions, non-ASCII content, files that do not
    /// end in a newline, and an unterminated code block.
    const SAMPLES: &[&str] = &[
        "no markers at all\njust prose\n",
        "before\n\\begin{code}\nfoo = bar\n\\end{code}\nafter\n",
        "before\n```agda\nfoo = bar\n```\nafter\n",
        "before\n\nsome code::\n\n    foo = bar\n\nafter\n",
        "before\n#+begin_src agda2\nfoo = bar\n#+end_src\nafter\n",
        "before\n\\agda{\nfoo = bar\n}\nafter\n",
        // Non-ASCII prose and code: columns are counted in `char`s, so the
        // position arithmetic has to agree with the byte offsets.
        "prosé ∀λ\n```agda\n_∘_ : A → B\n```\nπροζα\n",
        // No trailing newline, in prose and inside a block.
        "prose with no newline",
        "```agda\ncode with no newline",
        "\\begin{code}\nx = 1",
        // Unterminated blocks of every flavour.
        "```agda\nx = 1\n",
        "\\begin{code}\nx = 1\n",
        "#+begin_src agda2\nx = 1\n",
        "::\n\n    x = 1\n",
        // Markers doubled, indented, or commented out.
        "\\begin{code}\\begin{code}\nx\n\\end{code}\n",
        "% \\begin{code}\nx\n",
        "  ```agda  \nx\n  ```  \n",
        "```haskell\nnot agda\n```\n```agda\nagda\n```\n",
        // Blank lines only, and a lone newline.
        "\n",
        "   \n\t\n",
        "",
    ];

    #[test]
    fn processor_invariants_hold_across_formats() {
        for &s in SAMPLES {
            assert_processor_invariants(literate_tex, s);
            assert_processor_invariants(literate_rst, s);
            assert_processor_invariants(literate_org, s);
            assert_processor_invariants(literate_md_default, s);
            assert_processor_invariants(literate_md_agda_only, s);
            assert_processor_invariants(literate_tree, s);
        }
    }

    #[test]
    fn empty_input_is_a_single_empty_markup_layer_at_the_start() {
        let layers = literate_tex(Position::START, "");
        assert_eq!(layers.len(), 1);
        assert_eq!(layers[0].role, Markup);
        assert_eq!(layers[0].content, "");
        assert_eq!(
            layers[0].interval,
            Interval::new(Position::START, Position::START)
        );
    }

    /// The scenario named in the porting brief: a fenced code block starting
    /// on line 7 of a `.lagda.md` file must report its code as starting on
    /// line 7, not line 1.
    #[test]
    fn markdown_code_block_position_matches_the_source_line() {
        let src = "one\ntwo\nthree\nfour\n\n```agda\ncode-here\n```\n";
        let layers = literate_md(false, Position::START, src);
        let code = code_layers(&layers);
        assert_eq!(code.len(), 1);
        assert_eq!(code[0].content, "code-here\n");
        assert_eq!(code[0].interval.start.line, 7);
        assert_eq!(code[0].interval.start.col, 1);
        // And the layer's own range agrees with its interval.
        assert_eq!(code[0].range().to_interval(), Some(code[0].interval));
    }

    #[test]
    fn markdown_untagged_fence_is_code_by_default_but_not_with_only_agda_blocks() {
        let src = "```\nfoo\n```\n";
        let default_layers = literate_md(false, Position::START, src);
        assert_eq!(code_layers(&default_layers).len(), 1);

        let agda_only_layers = literate_md(true, Position::START, src);
        assert!(code_layers(&agda_only_layers).is_empty());
    }

    #[test]
    fn markdown_other_language_fence_is_never_code() {
        let src = "```python\nprint(1)\n```\nmore text\n";
        for only_agda in [false, true] {
            let layers = literate_md(only_agda, Position::START, src);
            assert!(code_layers(&layers).is_empty(), "only_agda={only_agda}");
        }
    }

    #[test]
    fn tex_code_block_position_and_end_marker_split() {
        let src = "intro\n\\begin{code}\nfoo = bar\n  \\end{code} trailing\nmore\n";
        let layers = literate_tex(Position::START, src);
        let code = code_layers(&layers);
        // Code layers: the newline immediately after `\begin{code}`, the
        // code line itself, and the blanks before `\end{code}`.
        assert_eq!(code.len(), 3);
        assert_eq!(code[0].content, "\n");
        assert_eq!(code[1].content, "foo = bar\n");
        assert_eq!(code[1].interval.start.line, 3);
        assert_eq!(code[2].content, "  ");
        // The markup carries neither the leading blanks nor a newline.
        let markup: Vec<&str> = layers
            .iter()
            .filter(|l| l.role == Markup)
            .map(|l| l.content.as_str())
            .collect();
        // ...and the last entry is `mkLayers`' end-of-file sentinel.
        assert_eq!(markup, vec!["\\begin{code}", "\\end{code}", ""]);
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == " trailing\n"));
    }

    #[test]
    fn tex_marker_after_unescaped_percent_does_not_start_a_code_block() {
        let src = "text % \\begin{code}\nmore\n";
        let layers = literate_tex(Position::START, src);
        assert!(code_layers(&layers).is_empty());
        assert!(layers
            .iter()
            .all(|l| l.role == Comment || l.content.is_empty()));
    }

    #[test]
    fn tex_marker_after_escaped_percent_does_start_a_code_block() {
        let src = "text \\% \\begin{code}\ncode\n\\end{code}\n";
        let layers = literate_tex(Position::START, src);
        // `\%` is an escaped percent, not LaTeX's comment character, so it
        // does not block recognition of `\begin{code}` later on the line.
        assert!(code_layers(&layers).iter().any(|l| l.content == "code\n"));
    }

    #[test]
    fn forester_code_block_uses_agda_brace_and_close_brace_markers() {
        let src = "prose\n\\agda{\nfoo = 1\n}\nmore prose\n";
        let layers = literate_tree(Position::START, src);
        let code = code_layers(&layers);
        // The newline right after `\agda{` is its own Code layer, then the
        // code line itself.
        assert_eq!(code.len(), 2);
        assert_eq!(code[0].content, "\n");
        assert_eq!(code[1].content, "foo = 1\n");
        assert_eq!(code[1].interval.start.line, 3);
        let markup: Vec<&str> = layers
            .iter()
            .filter(|l| l.role == Markup)
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(markup, vec!["\\agda{", "}", ""]);
    }

    #[test]
    fn rst_whole_line_markup_when_before_is_blank_or_empty() {
        let src = "::\n\n    code line\n\nafter\n";
        let layers = literate_rst(Position::START, src);
        assert!(layers
            .iter()
            .any(|l| l.role == Markup && l.content == "::\n"));
        assert_eq!(code_layers(&layers)[0].content, "    code line\n");
    }

    #[test]
    fn rst_split_markup_when_double_colon_follows_a_word() {
        let src = "like this::\n\n    code line\n\nafter\n";
        let layers = literate_rst(Position::START, src);
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == "like this:"));
        assert!(layers
            .iter()
            .any(|l| l.role == Markup && l.content == ":\n"));
        assert_eq!(code_layers(&layers)[0].content, "    code line\n");
    }

    #[test]
    fn rst_block_ends_at_the_first_line_breaking_the_established_indentation() {
        let src = "::\n\n    line one\n    line two\n  not indented enough\nafter\n";
        let layers = literate_rst(Position::START, src);
        let code_content: String = code_layers(&layers)
            .iter()
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(code_content, "    line one\n    line two\n");
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == "  not indented enough\n"));
    }

    #[test]
    fn org_begin_is_case_insensitive_and_requires_agda2() {
        let src = "text\n#+BEGIN_SRC agda2\nfoo\n#+End_Src\nafter\n";
        let layers = literate_org(Position::START, src);
        assert_eq!(code_layers(&layers)[0].content, "foo\n");

        let not_agda2 = "#+begin_src haskell\nfoo\n#+end_src\n";
        let layers2 = literate_org(Position::START, not_agda2);
        assert!(code_layers(&layers2).is_empty());
    }

    #[test]
    fn illiterate_preserves_length_and_blanks_non_code() {
        let src = "prose here\n\\begin{code}\nfoo = bar\n\\end{code}\nmore\n";
        let layers = literate_tex(Position::START, src);
        let out = illiterate(&layers);
        assert_eq!(out.len(), src.len());
        // The code contents survive verbatim...
        assert!(out.contains("foo = bar"));
        // ...but the prose word "prose" has been blanked to spaces.
        assert!(!out.contains("prose"));
        // Newlines are preserved so line numbers in the blanked text still
        // agree with the original file.
        assert_eq!(out.matches('\n').count(), src.matches('\n').count());
    }

    #[test]
    fn atomize_layers_pairs_every_character_with_its_role() {
        let layers = literate_org(Position::START, "#+begin_src agda2\nab\n#+end_src\n");
        let atoms = atomize_layers(&layers);
        let code_chars: String = atoms
            .iter()
            .filter(|(r, _)| is_code(*r))
            .map(|(_, c)| *c)
            .collect();
        assert_eq!(code_chars, "ab\n");
    }

    #[test]
    fn literate_exts_and_processors_cover_every_supported_format() {
        let exts = literate_exts();
        assert_eq!(
            exts,
            vec![
                ".lagda",
                ".lagda.rst",
                ".lagda.tex",
                ".lagda.md",
                ".lagda.org",
                ".lagda.tree",
                ".lagda.typ",
            ]
        );
        // `matches!` rather than `assert_eq!`: `FileType` is owned by another
        // module in this in-progress port and is not guaranteed to derive
        // `PartialEq`/`Debug` yet.
        let procs = literate_processors(false);
        assert!(matches!(
            procs.iter().find(|(e, _)| e == ".lagda").unwrap().1 .1,
            FileType::TexFileType
        ));
        assert!(matches!(
            procs.iter().find(|(e, _)| e == ".lagda.md").unwrap().1 .1,
            FileType::MdFileType
        ));
        assert!(matches!(
            procs.iter().find(|(e, _)| e == ".lagda.typ").unwrap().1 .1,
            FileType::TypstFileType
        ));
        assert!(matches!(
            procs.iter().find(|(e, _)| e == ".lagda.tree").unwrap().1 .1,
            FileType::TreeFileType
        ));
    }

    #[test]
    fn is_code_matches_only_the_code_role() {
        assert!(is_code(Code));
        assert!(!is_code(Markup));
        assert!(!is_code(Comment));
    }

    /// `mkLayers` recurses down to `mkLayers pos [] = emptyLiterate pos` for
    /// *every* input, not just the empty one, so every decomposition ends in
    /// a zero-width `Markup` layer sitting at the end-of-file position.  That
    /// layer is observable: `parseLiterateWithComments` turns each non-code
    /// layer into a token.
    #[test]
    fn every_decomposition_ends_in_an_empty_markup_layer_at_eof() {
        for &s in SAMPLES {
            for f in [
                literate_tex as Processor,
                literate_rst,
                literate_org,
                literate_md_default,
                literate_md_agda_only,
                literate_tree,
            ] {
                let layers = f(Position::START, s);
                let last = layers.last().unwrap();
                assert_eq!(last.role, Markup);
                assert_eq!(last.content, "");
                let eof = Position::START.move_by_str(s);
                assert_eq!(last.interval, Interval::new(eof, eof), "input {s:?}");
            }
        }
    }

    /// Upstream's `r_begin` is `(([^\%]|\\.)*)(\\begin\{code\}[^\n]*)(\n)?`,
    /// and POSIX leftmost-longest maximises the first group, so on a line
    /// carrying the marker twice the *second* one opens the block and the
    /// first is prose.  (`\b` is a legal escaped atom, so the scan steps over
    /// it.)  Verified against Agda 2.9.0.
    #[test]
    fn tex_opens_the_block_at_the_last_begin_code_on_the_line() {
        let src = "\\begin{code}\\begin{code}\nx = 1\n\\end{code}\n";
        let layers = literate_tex(Position::START, src);
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == "\\begin{code}"));
        let markup: Vec<&str> = layers
            .iter()
            .filter(|l| l.role == Markup)
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(markup, vec!["\\begin{code}", "\\end{code}", ""]);
        assert!(code_layers(&layers).iter().any(|l| l.content == "x = 1\n"));
    }

    /// `r_end`'s indentation is `[[:blank:]]*`, which `Text.Regex.TDFA`
    /// defines as tab and space only: a non-breaking space before
    /// `\end{code}` leaves the line inside the code block.
    #[test]
    fn tex_end_marker_accepts_only_tabs_and_spaces_as_indentation() {
        let ok = "\\begin{code}\nx\n \t\\end{code}\nafter\n";
        let layers = literate_tex(Position::START, ok);
        assert!(layers
            .iter()
            .any(|l| l.role == Markup && l.content == "\\end{code}"));

        let nbsp = "\\begin{code}\nx\n\u{a0}\\end{code}\nafter\n";
        let layers = literate_tex(Position::START, nbsp);
        assert!(
            layers
                .iter()
                .all(|l| !(l.role == Markup && l.content == "\\end{code}")),
            "a non-breaking space must not count as `[[:blank:]]`"
        );
        // The block therefore never closes, and `after` is code too.
        assert!(code_layers(&layers).iter().any(|l| l.content == "after\n"));
    }

    /// The same distinction for the Markdown fences, whose regexes use
    /// `[[:space:]]` — the six ASCII whitespace characters, not Unicode
    /// `White_Space`.
    #[test]
    fn markdown_fences_accept_only_ascii_whitespace_around_the_backticks() {
        for (src, opens) in [
            ("```agda \t\nx\n```\n", true),
            // Trailing: `[[:space:]]*` must reach the end of the line, and a
            // non-breaking space is not in the class, so this is not a fence.
            ("```agda\u{a0}\nx\n```\n", false),
            // Leading: whatever precedes the backticks is the unrestricted
            // `(.*)` prefix group, so this *is* a fence.
            ("\u{a0}```agda\nx\n```\n", true),
        ] {
            let layers = literate_md(false, Position::START, src);
            assert_eq!(
                !code_layers(&layers).is_empty(),
                opens,
                "unexpected verdict for {src:?}"
            );
        }
        // A closing fence with a non-breaking space does not close: the
        // block runs to the end of the file.
        let layers = literate_md(false, Position::START, "```agda\nx\n```\u{a0}\nafter\n");
        let code: String = code_layers(&layers)
            .iter()
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(code, "x\n```\u{a0}\nafter\n");
    }

    /// `literateRsT` is the one processor whose block structure is decided
    /// outside a regex, by `Data.Char.isSpace`/`isBlank` — which is Unicode,
    /// but *excludes* `U+0085`, `U+2028` and `U+2029`, unlike Rust's
    /// `char::is_whitespace`.  Each verdict below was read off Agda 2.9.0.
    #[test]
    fn rst_blank_line_test_follows_data_char_is_space() {
        for (c, blank) in [
            ('\u{a0}', true),
            ('\u{2007}', true),
            ('\u{3000}', true),
            ('\u{b}', true),
            ('\u{c}', true),
            ('\u{85}', false),
            ('\u{2028}', false),
            ('\u{180e}', false),
            ('\u{200b}', false),
        ] {
            let src = format!("::\n{c}\n    code\n");
            let layers = literate_rst(Position::START, &src);
            // A blank line keeps the "looking for the indented block" state
            // alive, so `    code` becomes Code; a non-blank one ends the
            // search before it starts and everything stays prose.
            assert_eq!(
                !code_layers(&layers).is_empty(),
                blank,
                "wrong blankness verdict for U+{:04X}",
                c as u32
            );
        }
    }

    /// Org's `[[:space:]]+` after `agda2` is ASCII too, and the marker needs
    /// at least one of them: `#+begin_src agda2` at the very end of a file
    /// with no newline does not open a block.
    #[test]
    fn org_begin_needs_ascii_whitespace_after_agda2() {
        for (src, opens) in [
            ("#+begin_src agda2\nx\n#+end_src\n", true),
            ("#+begin_src agda2 :tangle yes\nx\n#+end_src\n", true),
            // No whitespace at all after `agda2` (end of file): `[[:space:]]+`
            // is not satisfied.
            ("#+begin_src agda2", false),
            // A non-breaking space is not `[[:space:]]`.
            ("#+begin_src agda2\u{a0}\nx\n#+end_src\n", false),
            ("#+begin_src agda2extra\nx\n#+end_src\n", false),
        ] {
            let layers = literate_org(Position::START, src);
            assert_eq!(
                !code_layers(&layers).is_empty(),
                opens,
                "unexpected verdict for {src:?}"
            );
        }
    }

    /// A whole `.lagda.md` file shaped like the ones in the 1lab development:
    /// several `` ```agda `` blocks, some inside HTML comments, one
    /// `` ```haskell `` block, and prose in between.  Every code layer must
    /// report the source line it actually occupies.
    #[test]
    fn markdown_multi_block_file_reports_every_block_at_its_own_line() {
        let src = "<!--\n\
                   ```agda\n\
                   open import 1Lab.Type\n\
                   ```\n\
                   -->\n\
                   \n\
                   ```agda\n\
                   module Example where\n\
                   ```\n\
                   \n\
                   # Heading\n\
                   \n\
                   ```haskell\n\
                   main = pure ()\n\
                   ```\n\
                   \n\
                   Some prose with a ``` in it? No: only at end of line.\n\
                   \n\
                   ```agda\n\
                   _∘_ : Set → Set\n\
                   ```\n";
        let layers = assert_processor_invariants(literate_md_default, src);
        let code = code_layers(&layers);
        let got: Vec<(u32, &str)> = code
            .iter()
            .map(|l| (l.interval.start.line, l.content.as_str()))
            .collect();
        assert_eq!(
            got,
            vec![
                (3, "open import 1Lab.Type\n"),
                (8, "module Example where\n"),
                (20, "_∘_ : Set → Set\n"),
            ]
        );
        // The Haskell block is not code, and neither is the prose line that
        // merely mentions a fence.
        assert!(!illiterate(&layers).contains("main"));
        // Blanking leaves the code exactly where it was, so the line numbers
        // of the blanked text are the line numbers of the original.  Lengths
        // agree character for character (not byte for byte: `bleach` maps a
        // multi-byte character to one space).
        let blanked = illiterate(&layers);
        assert_eq!(blanked.chars().count(), src.chars().count());
        for (line, content) in got {
            let nth: &str = blanked.lines().nth(line as usize - 1).unwrap();
            assert_eq!(nth, content.trim_end_matches('\n'));
        }
    }

    /// The `--literate-markdown-only-agda-blocks` mode, on the same shape of
    /// input: an untagged fence's *contents* become `Comment`, and the fence
    /// lines themselves stay `Comment` rather than becoming `Markup`.
    #[test]
    fn markdown_only_agda_blocks_keeps_untagged_fences_entirely_as_comment() {
        let src = "```\nnot agda\n```\n\n```agda\nagda\n```\n";
        let layers = assert_processor_invariants(literate_md_agda_only, src);
        let code = code_layers(&layers);
        assert_eq!(code.len(), 1);
        assert_eq!(code[0].content, "agda\n");
        assert_eq!(code[0].interval.start.line, 6);
        let markup: Vec<&str> = layers
            .iter()
            .filter(|l| l.role == Markup)
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(markup, vec!["```agda\n", "```\n", ""]);
    }

    /// The Forester processor closes a block at the first `}` at the start of
    /// a line, and — like literate TeX — opens at the last `\agda{`.
    #[test]
    fn forester_opens_at_the_last_marker_and_closes_at_a_leading_brace() {
        let src = "\\agda{\\agda{\nx = 1\n}\n\\p{prose with } inside}\n";
        let layers = assert_processor_invariants(literate_tree, src);
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == "\\agda{"));
        let code: String = code_layers(&layers)
            .iter()
            .map(|l| l.content.as_str())
            .collect();
        assert_eq!(code, "\nx = 1\n");
    }

    /* ---------------------------------------------------------------------- */
    /* parseLiterateWithComments                                              */
    /* ---------------------------------------------------------------------- */

    /// Lex the illiterated source of `src` keeping comments, then weave the
    /// prose layers back in.  This is `parseLiterateWithComments` end to end,
    /// minus the `warning` call, which belongs to the caller's monad.
    fn spanning_comments(f: Processor, src: &str) -> (Vec<crate::parser::tokens::Token>, Vec<Range>) {
        use crate::parser::lexer::Lexer;
        use crate::parser::monad::ParseFlags;
        use crate::position::SrcFile;

        let layers = f(Position::START, src);
        let code = illiterate(&layers);
        // `tokensParser`'s `parseFlags` is `withComments`; with the default
        // flags the comment tokens are dropped and no overlap can be seen.
        let flags = ParseFlags {
            keep_comments: true,
        };
        let tokens = crate::parser::grammar::tokens_parser(Lexer::new(
            SrcFile::NONE,
            &code,
            flags,
        ))
        .expect("the fixture lexes");
        interleave_literate_tokens(tokens, &layers)
    }

    #[test]
    fn a_comment_that_stays_inside_one_code_block_does_not_overlap() {
        // The control: `illiterate` blanks the prose, so an ordinary comment
        // inside a fenced block ends before the next prose layer begins.
        let (_, overlaps) = spanning_comments(
            literate_md_default,
            "```\n{- just a comment -}\nx = Set\n```\n\nprose\n",
        );
        assert!(overlaps.is_empty(), "{overlaps:?}");
    }

    /// `test/Fail/MdSpanningComment.lagda.md`, verbatim.
    const MD_SPANNING: &str = "```\n   {- The only thing in between\n```\n\n```\n      is markup -}\n```\n\n```\n  {- a\n```\n\nThis is intermediate text.\n\n```\n  b -}\n```\n";

    #[test]
    fn a_markdown_comment_spanning_a_text_block_is_an_overlap() {
        let (_, overlaps) = spanning_comments(literate_md_default, MD_SPANNING);
        // Two comments, as in `MdSpanningComment.err`, at 2.4-6.19 and
        // 10.3-16.7 — the `.err` positions, which are what the warning
        // reports.
        let spans: Vec<(u32, u32, u32, u32)> = overlaps
            .iter()
            .map(|r| {
                let s = r.start().expect("a token has a range");
                let e = r.end().expect("a token has a range");
                (s.line, s.col, e.line, e.col)
            })
            .collect();
        assert_eq!(spans, vec![(2, 4, 6, 19), (10, 3, 16, 7)]);
    }

    /// `test/Fail/RsTSpanningComment.lagda.rst`, verbatim.
    const RST_SPANNING: &str =
        "::\n   {- The only thing in between\n\n::\n      is markup -}\n\n::\n  {- a\n\nThis is intermediate text.\n\n::\n  b -}\n";

    #[test]
    fn an_rst_comment_spanning_a_text_block_is_an_overlap() {
        let (_, overlaps) = spanning_comments(literate_rst, RST_SPANNING);
        // `RsTSpanningComment.err`: 2.4-5.19 and 8.3-13.7.
        let spans: Vec<(u32, u32, u32, u32)> = overlaps
            .iter()
            .map(|r| {
                let s = r.start().expect("a token has a range");
                let e = r.end().expect("a token has a range");
                (s.line, s.col, e.line, e.col)
            })
            .collect();
        assert_eq!(spans, vec![(2, 4, 5, 19), (8, 3, 13, 7)]);
    }

    /// `test/Fail/TeXSpanningComment.lagda.tex`, verbatim.
    const TEX_SPANNING: &str =
        "\\begin{code}\n  {- a\n\\end{code}\n\n\\begin{code}\n  b -}\n\\end{code}\n";

    #[test]
    fn a_tex_comment_spanning_a_text_block_is_an_overlap() {
        let (_, overlaps) = spanning_comments(literate_tex, TEX_SPANNING);
        // `TeXSpanningComment.err`: 2.3-6.7.
        let spans: Vec<(u32, u32, u32, u32)> = overlaps
            .iter()
            .map(|r| {
                let s = r.start().expect("a token has a range");
                let e = r.end().expect("a token has a range");
                (s.line, s.col, e.line, e.col)
            })
            .collect();
        assert_eq!(spans, vec![(2, 3, 6, 7)]);
    }

    #[test]
    fn the_prose_layers_come_back_as_tex_and_markup_tokens() {
        // The other half of `parseLiterateWithComments`: a `Comment` layer
        // becomes `TokTeX` and a `Markup` layer `TokMarkup`, and the code
        // tokens keep their places between them.
        use crate::parser::tokens::Token;
        let (tokens, _) =
            spanning_comments(literate_md_default, "prose\n\n```\nx = Set\n```\n");
        assert!(
            tokens.iter().any(|t| matches!(t, Token::TokTeX(..))),
            "no TokTeX in {tokens:?}"
        );
        assert!(
            tokens.iter().any(|t| matches!(t, Token::TokMarkup(..))),
            "no TokMarkup"
        );
        // Weaving must not lose a code token.
        assert!(tokens.iter().any(|t| matches!(t, Token::TokId(..))));
    }

    #[test]
    fn interleaving_is_order_preserving_and_loses_nothing() {
        use crate::parser::tokens::Token;
        let src = "prose\n\n```\nx = Set\n```\n\nmore\n\n```\ny = Set\n```\n";
        let layers = literate_md_default(Position::START, src);
        let n_prose = layers.iter().filter(|l| !is_code_layer(l)).count();
        let (tokens, _) = spanning_comments(literate_md_default, src);
        let n_woven = tokens
            .iter()
            .filter(|t| matches!(t, Token::TokTeX(..) | Token::TokMarkup(..)))
            .count();
        assert_eq!(n_woven, n_prose);
        // Starts are non-decreasing: the merge is a merge.
        let starts: Vec<Option<Position>> =
            tokens.iter().map(|t| t.range().start()).collect();
        let mut sorted = starts.clone();
        sorted.sort();
        assert_eq!(starts, sorted, "the woven stream is out of order");
    }
}
