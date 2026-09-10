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
//!   general regex evaluated against a pattern string. For every pattern
//!   here the marker (`` \begin{code} ``, `` ``` ``, `#+begin_src agda2`, ...)
//!   occurs at most once per line in a well-formed literate file, and for
//!   that case the recognizers are semantically identical to the upstream
//!   regexes: leftmost/rightmost tie-breaks are called out at each call site
//!   they matter for. A line engineered to contain the marker text twice
//!   with adversarial escaping could in principle pick a different split
//!   than GHC's TDFA backtracker would; this is not a scenario literate Agda
//!   source ever produces.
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
//! * Rust's `char::is_whitespace` (Unicode `White_Space`) stands in for
//!   Haskell's `Data.Char.isSpace`; the two disagree on a small number of
//!   obscure control/format code points that do not occur in practice in
//!   literate source text.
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
/// either way); if every token is empty — including the case of no tokens at
/// all — the result is [`empty_literate`], matching the Haskell recursion's
/// base case (it only bottoms out at `mkLayers pos [] = emptyLiterate pos`,
/// which is reached whether the input list was empty to start with or became
/// empty after every element was filtered as `""`).
fn mk_layers(pos: Position, tokens: Vec<(LayerRole, String)>) -> Layers {
    let mut out = Vec::with_capacity(tokens.len());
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
    if out.is_empty() {
        empty_literate(pos)
    } else {
        out
    }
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

/// A "blank" character: whitespace other than newline. `isBlank`.
fn is_blank(c: char) -> bool {
    c.is_whitespace() && c != '\n'
}

/// The maximal prefix of `line` made up of [`is_blank`] characters.
fn leading_blanks(line: &str) -> &str {
    let end = line.find(|c: char| !is_blank(c)).unwrap_or(line.len());
    &line[..end]
}

/// Replace everything but whitespace-other-than-tab with a space, one
/// character for one character so that string length (and hence position)
/// is preserved. `bleach`.
fn bleach(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_whitespace() && c != '\t' {
                c
            } else {
                ' '
            }
        })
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

/// Find the leftmost occurrence of `marker` in `line` such that no
/// unescaped `%` (LaTeX's comment character) precedes it — a raw `%` before
/// the marker means it is themselves commented out and does not start a
/// code block. `\X` (any backslash pair) is treated as one escaped atom and
/// may itself precede the marker freely. Shared by `literateTeX` and (for
/// upstream-parity — see the module docs) `literateTree`, both of which
/// reuse the `(([^\%]|\\.)*)(marker...)` shape of `r_begin`/`tree_begin`.
fn find_percent_guarded_marker(line: &str, marker: &str) -> Option<usize> {
    let mut consumed = 0usize;
    loop {
        if line[consumed..].starts_with(marker) {
            return Some(consumed);
        }
        let mut chars = line[consumed..].chars();
        let c = chars.next()?;
        if c == '%' {
            return None;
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
                let blanks = leading_blanks(line);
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
        if after_agda.chars().all(char::is_whitespace) {
            return Some((pre, format!("```agda{after_agda}"), "agda"));
        }
    }
    if tail.chars().all(char::is_whitespace) {
        return Some((pre, format!("```{tail}"), ""));
    }
    None
}

/// Recognize a fence with any other language tag, e.g. `` ```python ``:
/// optional leading blanks, `` ``` ``, `[a-zA-Z0-9-]*`, optional trailing
/// blanks, and nothing else on the line. `md_begin_other`.
fn md_begin_other(line: &str) -> bool {
    let blanks = leading_blanks(line);
    let Some(after_fence) = line[blanks.len()..].strip_prefix("```") else {
        return false;
    };
    let tag_end = after_fence
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
        .unwrap_or(after_fence.len());
    after_fence[tag_end..].chars().all(char::is_whitespace)
}

/// Recognize a closing fence: optional leading whitespace, `` ``` ``,
/// optional trailing whitespace, nothing else on the line. `md_end`.
fn md_end(line: &str) -> bool {
    match line
        .trim_start_matches(char::is_whitespace)
        .strip_prefix("```")
    {
        Some(rest) => rest.chars().all(char::is_whitespace),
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
    match line
        .trim_start_matches(char::is_whitespace)
        .strip_prefix("..")
    {
        None => false,
        Some(rest) => rest.is_empty() || rest.chars().next().is_some_and(char::is_whitespace),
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
        if after.chars().all(char::is_whitespace) {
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
                if line.chars().all(char::is_whitespace) {
                    out.push((Markup, line.to_string()));
                    RstState::CodeSeek
                } else {
                    let blanks = leading_blanks(line);
                    if blanks.is_empty() {
                        rst_dispatch_line(line, &mut out)
                    } else {
                        out.push((Code, line.to_string()));
                        RstState::Indented(blanks.to_string())
                    }
                }
            }
            RstState::Indented(ind) => {
                if line.chars().all(char::is_whitespace) || line.starts_with(ind.as_str()) {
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
            .is_some_and(char::is_whitespace)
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
    let trimmed = line.trim_start_matches(char::is_whitespace);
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

    /// The invariants `Processor` documents upstream: never empty, and the
    /// concatenation of layer contents reconstructs the input exactly.
    fn assert_processor_invariants(f: Processor, s: &str) -> Layers {
        let layers = f(Position::START, s);
        assert!(!layers.is_empty(), "processor produced no layers for {s:?}");
        let reconstructed: String = layers.iter().map(|l| l.content.as_str()).collect();
        assert_eq!(
            reconstructed, s,
            "layer contents do not reconstruct the input"
        );
        layers
    }

    #[test]
    fn processor_invariants_hold_across_formats() {
        let samples = [
            "no markers at all\njust prose\n",
            "before\n\\begin{code}\nfoo = bar\n\\end{code}\nafter\n",
            "before\n```agda\nfoo = bar\n```\nafter\n",
            "before\n\nsome code::\n\n    foo = bar\n\nafter\n",
            "before\n#+begin_src agda2\nfoo = bar\n#+end_src\nafter\n",
            "before\n\\agda{\nfoo = bar\n}\nafter\n",
            "",
        ];
        for s in samples {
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
        assert_eq!(markup, vec!["\\begin{code}", "\\end{code}"]);
        assert!(layers
            .iter()
            .any(|l| l.role == Comment && l.content == " trailing\n"));
    }

    #[test]
    fn tex_marker_after_unescaped_percent_does_not_start_a_code_block() {
        let src = "text % \\begin{code}\nmore\n";
        let layers = literate_tex(Position::START, src);
        assert!(code_layers(&layers).is_empty());
        assert!(layers.iter().all(|l| l.role == Comment));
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
        assert_eq!(markup, vec!["\\agda{", "}"]);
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
}
