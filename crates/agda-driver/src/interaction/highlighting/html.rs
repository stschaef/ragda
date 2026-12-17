//! Mirrors the rendering half of `Agda.Interaction.Highlighting.HTML.Base`,
//! and `Agda.Interaction.Highlighting.HTML.Forester`.
//!
//! Given a module's source text and its `iHighlighting`, produce the page
//! the HTML backend writes for it.  The file system half (`defaultPageGen`,
//! `prepareCommonDestinationAssets`) and the backend itself
//! (`Agda.Interaction.Highlighting.HTML.Backend`) live in `agda-cli`, which
//! is where the modules of a run and their highlighting are.
//!
//! # Deviation from the Haskell original
//!
//! Upstream builds a `blaze-html` `Html` value and renders it with either
//! `Text.Blaze.Html.Renderer.Text.renderHtml` or the Forester renderer.
//! Here [`Markup`] is the fragment of blaze's `MarkupM` the page uses
//! (`Parent`, `Leaf`, escaped and pre-escaped `Content`), and the two
//! renderers are [`render_html`] and [`render_forester`], each a port of the
//! corresponding blaze traversal over that fragment.
//!
//! Every case `HTML.Base` reaches with `__IMPOSSIBLE__`, and the one aspect
//! whose `show` is not ported (`URL`), is an `Err`: the caller refuses
//! rather than write a page `agda` would not.

use super::precise::HighlightingInfo;
use agda_syntax::common::aspect::{Aspect, Aspects, Induction, NameKind, OtherAspect};
use agda_syntax::common::FileType;

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

/// `htmlDataDir`: the Agda data directory containing the files for the HTML
/// backend.
pub const HTML_DATA_DIR: &str = "html";

/// `defaultCSSFile`.
pub const DEFAULT_CSS_FILE: &str = "Agda.css";

/// `occurrenceHighlightJsFile`.
pub const OCCURRENCE_HIGHLIGHT_JS_FILE: &str = "highlight-hover.js";

/// `defaultHTMLDir` (`HTML/Backend.hs`).
pub const DEFAULT_HTML_DIR: &str = "html";

/// `rstDelimiter`.
const RST_DELIMITER: &str = ".. raw:: html\n";

/// `orgDelimiterStart`.
const ORG_DELIMITER_START: &str = "#+BEGIN_EXPORT html\n<pre class=\"Agda\">\n";

/// `orgDelimiterEnd`.
const ORG_DELIMITER_END: &str = "</pre>\n#+END_EXPORT\n";

/// `HtmlHighlight`: how to highlight the file.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum HtmlHighlight {
    #[default]
    HighlightAll,
    HighlightCode,
    HighlightAuto,
}

impl HtmlHighlight {
    /// `parseHtmlHighlightFlag` (`HTML/Backend.hs`).
    pub fn parse(opt: &str) -> Result<HtmlHighlight, String> {
        match opt {
            "code" => Ok(HtmlHighlight::HighlightCode),
            "all" => Ok(HtmlHighlight::HighlightAll),
            "auto" => Ok(HtmlHighlight::HighlightAuto),
            _ => Err(format!("Invalid option <{opt}>, expected <all>, <auto> or <code>")),
        }
    }
}

/// `highlightOnlyCode`.
pub fn highlight_only_code(h: HtmlHighlight, ft: FileType) -> bool {
    match h {
        HtmlHighlight::HighlightAll => false,
        HtmlHighlight::HighlightCode => true,
        HtmlHighlight::HighlightAuto => match ft {
            FileType::AgdaFileType => false,
            FileType::MdFileType => true,
            FileType::RstFileType => true,
            FileType::OrgFileType => true,
            FileType::TypstFileType => true,
            FileType::TreeFileType => true,
            FileType::TexFileType => false,
        },
    }
}

/// `highlightedFileExt`: the generated file's extension.
pub fn highlighted_file_ext(h: HtmlHighlight, ft: FileType) -> &'static str {
    if !highlight_only_code(h, ft) {
        return "html";
    }
    match ft {
        FileType::AgdaFileType => "html",
        FileType::MdFileType => "md",
        FileType::RstFileType => "rst",
        FileType::TexFileType => "tex",
        FileType::OrgFileType => "org",
        FileType::TypstFileType => "typ",
        FileType::TreeFileType => "tree",
    }
}

/// `HtmlOptions`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HtmlOptions {
    /// `htmlOptDir`.
    pub dir: String,
    /// `htmlOptHighlight`.
    pub highlight: HtmlHighlight,
    /// `htmlOptHighlightOccurrences`.
    pub highlight_occurrences: bool,
    /// `htmlOptCssFile`.
    pub css_file: Option<String>,
}

impl Default for HtmlOptions {
    /// `htmlOptsOfFlags initialHtmlFlags`.
    fn default() -> Self {
        HtmlOptions {
            dir: DEFAULT_HTML_DIR.to_owned(),
            highlight: HtmlHighlight::HighlightAll,
            highlight_occurrences: false,
            css_file: None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* File names                                                                 */
/* -------------------------------------------------------------------------- */

/// `Network.URI.Encode.encode`: every character but the unreserved ones
/// (`A-Z a-z 0-9 - _ . ~`) as the `%XX` escapes of its UTF-8 bytes.
pub fn uri_encode(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | '~') {
            out.push(c);
        } else {
            let mut buf = [0u8; 4];
            for b in c.encode_utf8(&mut buf).bytes() {
                out.push_str(&format!("%{b:02X}"));
            }
        }
    }
    out
}

/// `System.FilePath.(<.>)`: add an extension.
fn add_extension(file: &str, ext: &str) -> String {
    if ext.is_empty() {
        file.to_owned()
    } else if ext.starts_with('.') {
        format!("{file}{ext}")
    } else {
        format!("{file}.{ext}")
    }
}

/// `System.FilePath.Posix.(</>)`.
pub fn combine_path(dir: &str, file: &str) -> String {
    if file.starts_with('/') || dir.is_empty() {
        file.to_owned()
    } else if file.is_empty() {
        dir.to_owned()
    } else if dir.ends_with('/') {
        format!("{dir}{file}")
    } else {
        format!("{dir}/{file}")
    }
}

/// `modToFile`: converts a module name (`render (pretty m)`) to the
/// corresponding file name.
pub fn mod_to_file(m: &str, ext: &str) -> String {
    uri_encode(&add_extension(m, ext))
}

/* -------------------------------------------------------------------------- */
/* Markup                                                                     */
/* -------------------------------------------------------------------------- */

/// The fragment of blaze's `MarkupM` the pages are made of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Markup {
    /// `Parent`, with the attributes `!` attached, in order.
    Parent {
        tag: &'static str,
        attrs: Vec<(&'static str, String)>,
        children: Vec<Markup>,
    },
    /// `Leaf`: a void element.
    Leaf { tag: &'static str, attrs: Vec<(&'static str, String)> },
    /// `Content (String s)`: `toHtml`, escaped by the HTML renderer.
    Text(String),
    /// `Content (PreEscaped s)`: `preEscapedToHtml`.
    PreEscaped(String),
}

/// `Text.Blaze.Renderer.Utf8`'s `escapeMarkupEntities`.
fn escape_into(out: &mut String, s: &str) {
    for c in s.chars() {
        match c {
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
}

/// `Text.Blaze.Html.Renderer.Text.renderHtml`.
pub fn render_html(ms: &[Markup]) -> String {
    fn attrs(out: &mut String, attrs: &[(&'static str, String)]) {
        for (k, v) in attrs {
            out.push(' ');
            out.push_str(k);
            out.push_str("=\"");
            escape_into(out, v);
            out.push('"');
        }
    }
    fn go(out: &mut String, m: &Markup) {
        match m {
            Markup::Parent { tag, attrs: a, children } => {
                out.push('<');
                out.push_str(tag);
                attrs(out, a);
                out.push('>');
                for c in children {
                    go(out, c);
                }
                out.push_str("</");
                out.push_str(tag);
                out.push('>');
            }
            Markup::Leaf { tag, attrs: a } => {
                out.push('<');
                out.push_str(tag);
                attrs(out, a);
                out.push('>');
            }
            Markup::Text(s) => escape_into(out, s),
            Markup::PreEscaped(s) => out.push_str(s),
        }
    }
    let mut out = String::new();
    for m in ms {
        go(&mut out, m);
    }
    out
}

/// `wrap_verb`: escape for the Forester lexer.
fn wrap_verb(out: &mut String, s: &str) {
    for c in s.chars() {
        match c {
            '[' => out.push_str("\\startverb[\\stopverb"),
            ']' => out.push_str("\\startverb]\\stopverb"),
            c => out.push(c),
        }
    }
}

/// `renderForesterHtml` (`HTML/Forester.hs`): `renderMarkupBuilderWith`
/// over the same markup.  Content is not escaped, only `wrap_verb`ed; a
/// parent is `\<html:tag>[k]{v}...{content}`, a leaf `<html:tag>[k]{v}...{}`.
pub fn render_forester(ms: &[Markup]) -> String {
    fn attrs(out: &mut String, attrs: &[(&'static str, String)]) {
        // `AddAttribute` prepends its own to the ones further out, and `!!`
        // applies the first attribute innermost: they come out in order.
        for (k, v) in attrs {
            out.push('[');
            out.push_str(k);
            out.push_str("]{");
            wrap_verb(out, v);
            out.push('}');
        }
    }
    fn go(out: &mut String, m: &Markup) {
        match m {
            Markup::Parent { tag, attrs: a, children } => {
                out.push_str("\\<html:");
                out.push_str(tag);
                out.push('>');
                attrs(out, a);
                out.push('{');
                for c in children {
                    go(out, c);
                }
                out.push('}');
            }
            Markup::Leaf { tag, attrs: a } => {
                out.push_str("<html:");
                out.push_str(tag);
                out.push('>');
                attrs(out, a);
                out.push_str("{}");
            }
            Markup::Text(s) | Markup::PreEscaped(s) => wrap_verb(out, s),
        }
    }
    let mut out = String::new();
    for m in ms {
        go(&mut out, m);
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Tokens                                                                     */
/* -------------------------------------------------------------------------- */

/// `TokenInfo`: position, contents, aspects.
#[derive(Clone, Debug)]
pub struct TokenInfo {
    pub pos: usize,
    pub text: String,
    pub aspects: Aspects,
}

/// `tokenStream`: the source, character by character, grouped into maximal
/// runs whose `IntMap.lookup pos (toMap info)` agree (`Maybe Aspects`'s
/// `Eq`, which ignores `note`).
pub fn token_stream(contents: &str, info: &HighlightingInfo) -> Vec<TokenInfo> {
    let entries = info.to_list();
    let mut k = 0;
    let mut out: Vec<TokenInfo> = Vec::new();
    let mut cur: Option<(Option<&Aspects>, TokenInfo)> = None;
    for (i, c) in contents.chars().enumerate() {
        let pos = i as i64 + 1;
        while k < entries.len() && entries[k].0.to <= pos {
            k += 1;
        }
        let mi = entries.get(k).filter(|(r, _)| r.from <= pos).map(|(_, a)| a);
        match &mut cur {
            Some((m, t)) if *m == mi => t.text.push(c),
            _ => {
                if let Some((_, t)) = cur.take() {
                    out.push(t);
                }
                cur = Some((
                    mi,
                    TokenInfo { pos: i + 1, text: c.to_string(), aspects: mi.cloned().unwrap_or_default() },
                ));
            }
        }
    }
    if let Some((_, t)) = cur {
        out.push(t);
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Code                                                                       */
/* -------------------------------------------------------------------------- */

/// `show` of a `NameKind`, as `aspectClasses` spells it.
fn show_kind(k: NameKind) -> &'static str {
    match k {
        NameKind::Bound => "Bound",
        NameKind::Generalizable => "Generalizable",
        NameKind::Constructor(Induction::Inductive) => "InductiveConstructor",
        NameKind::Constructor(Induction::CoInductive) => "CoinductiveConstructor",
        NameKind::Datatype => "Datatype",
        NameKind::Field => "Field",
        NameKind::Function => "Function",
        NameKind::Module => "Module",
        NameKind::Postulate => "Postulate",
        NameKind::Primitive => "Primitive",
        NameKind::Record => "Record",
        NameKind::Argument => "Argument",
        NameKind::Macro => "Macro",
    }
}

/// `show` of an `OtherAspect`.
fn show_other_aspect(a: OtherAspect) -> &'static str {
    match a {
        OtherAspect::Error => "Error",
        OtherAspect::ErrorWarning => "ErrorWarning",
        OtherAspect::DottedPattern => "DottedPattern",
        OtherAspect::UnsolvedMeta => "UnsolvedMeta",
        OtherAspect::UnsolvedConstraint => "UnsolvedConstraint",
        OtherAspect::TerminationProblem => "TerminationProblem",
        OtherAspect::PositivityProblem => "PositivityProblem",
        OtherAspect::Deadcode => "Deadcode",
        OtherAspect::ShadowingInTelescope => "ShadowingInTelescope",
        OtherAspect::CoverageProblem => "CoverageProblem",
        OtherAspect::TypeChecks => "TypeChecks",
        OtherAspect::MissingDefinition => "MissingDefinition",
        OtherAspect::InstanceProblem => "InstanceProblem",
        OtherAspect::CosmeticProblem => "CosmeticProblem",
        OtherAspect::CatchallClause => "CatchallClause",
        OtherAspect::ConfluenceProblem => "ConfluenceProblem",
        OtherAspect::Mismatch => "Mismatch",
        OtherAspect::Section => "Section",
    }
}

/// `aspectClasses`.
fn aspect_classes(a: &Aspect) -> Result<Vec<&'static str>, String> {
    Ok(match a {
        Aspect::Name(mk, op) => {
            let mut v: Vec<&'static str> = mk.iter().map(|k| show_kind(*k)).collect();
            if *op {
                v.push("Operator");
            }
            v
        }
        Aspect::Comment => vec!["Comment"],
        Aspect::Keyword => vec!["Keyword"],
        Aspect::String => vec!["String"],
        Aspect::Number => vec!["Number"],
        Aspect::Hole => vec!["Hole"],
        Aspect::Symbol => vec!["Symbol"],
        Aspect::PrimitiveType => vec!["PrimitiveType"],
        Aspect::Pragma => vec!["Pragma"],
        Aspect::Background => vec!["Background"],
        Aspect::Markup => vec!["Markup"],
        // `show (URL t)` is `URL` and Haskell's `show` of the text.
        Aspect::URL(_) => return Err("rendering the class of a URL aspect is not ported".to_owned()),
    })
}

/// `mkHtml`.
fn mk_html(t: &TokenInfo) -> Result<Vec<Markup>, String> {
    let text = Markup::Text(t.text.clone());
    // Andreas, 2017-06-16, issue #2605: no anchors for whitespace.
    if t.aspects == Aspects::empty() {
        return Ok(vec![text]);
    }
    annotate(t.pos, &t.aspects, text)
}

/// `annotate`: the anchors that enable referencing the token.  A numeric
/// one at the file position, always, and a named one before it at the
/// definition site of a name with a pretty anchor.
fn annotate(pos: usize, mi: &Aspects, html: Markup) -> Result<Vec<Markup>, String> {
    let mut classes: Vec<&'static str> = Vec::new();
    // `noteClasses`: notes are not included.
    classes.extend(mi.other_aspects.iter().map(|a| show_other_aspect(*a)));
    if let Some(a) = &mi.aspect {
        classes.extend(aspect_classes(a)?);
    }
    let mut pos_attrs: Vec<(&'static str, String)> = vec![("id", pos.to_string())];
    if let Some(d) = &mi.definition_site {
        // `link`: a definition site at the top of a file links to the file.
        let mut href = uri_encode(&mod_to_file(&d.module.to_string(), "html"));
        if d.pos > 1 {
            href.push('#');
            href.push_str(&uri_encode(&d.pos.to_string()));
        }
        pos_attrs.push(("href", href));
    }
    if !classes.is_empty() {
        pos_attrs.push(("class", classes.join(" ")));
    }
    let mut out = Vec::with_capacity(2);
    if let Some(d) = &mi.definition_site {
        if d.here {
            if let Some(anchor) = &d.anchor {
                out.push(Markup::Parent { tag: "a", attrs: vec![("id", anchor.clone())], children: Vec::new() });
            }
        }
    }
    out.push(Markup::Parent { tag: "a", attrs: pos_attrs, children: vec![html] });
    Ok(out)
}

/// `backgroundOrAgdaToHtml`.
fn background_or_agda_to_html(t: &TokenInfo) -> Result<Vec<Markup>, String> {
    match &t.aspects.aspect {
        Some(Aspect::Background) => Ok(vec![Markup::PreEscaped(t.text.clone())]),
        Some(Aspect::Markup) => Err("a Markup token inside a literate chunk (__IMPOSSIBLE__)".to_owned()),
        _ => mk_html(t),
    }
}

/// `Data.List.Split.splitWhen`, on `(== Just Markup) . aspect`.
fn split_by_markup(tokens: &[TokenInfo]) -> Vec<&[TokenInfo]> {
    tokens.split(|t| matches!(t.aspects.aspect, Some(Aspect::Markup))).collect()
}

fn contains_code(tokens: &[TokenInfo]) -> bool {
    tokens.iter().any(|t| !matches!(t.aspects.aspect, Some(Aspect::Background)))
}

/// `mkMd`.
fn mk_md(tokens: &[TokenInfo]) -> Result<Vec<Markup>, String> {
    let mut inner = Vec::new();
    for t in tokens {
        inner.extend(background_or_agda_to_html(t)?);
    }
    if contains_code(tokens) {
        Ok(vec![Markup::Parent { tag: "pre", attrs: vec![("class", "Agda".to_owned())], children: inner }])
    } else {
        Ok(inner)
    }
}

/// `mkRst`.
fn mk_rst(tokens: &[TokenInfo]) -> Result<Vec<Markup>, String> {
    let mut out = vec![Markup::Text(RST_DELIMITER.to_owned())];
    for t in tokens {
        out.extend(background_or_agda_to_html(t)?);
    }
    Ok(out)
}

/// `mkOrg`.
fn mk_org(tokens: &[TokenInfo]) -> Result<Vec<Markup>, String> {
    let code = contains_code(tokens);
    let mut out = Vec::new();
    if code {
        out.push(Markup::PreEscaped(ORG_DELIMITER_START.to_owned()));
    }
    for t in tokens {
        out.extend(background_or_agda_to_html(t)?);
    }
    if code {
        out.push(Markup::PreEscaped(ORG_DELIMITER_END.to_owned()));
    }
    Ok(out)
}

/// `code`: the HTML displaying the code.
pub fn code(only_code: bool, ft: FileType, tokens: &[TokenInfo]) -> Result<Vec<Markup>, String> {
    let mut out = Vec::new();
    if !only_code || ft == FileType::AgdaFileType {
        for t in tokens {
            out.extend(mk_html(t)?);
        }
        return Ok(out);
    }
    let chunk: fn(&[TokenInfo]) -> Result<Vec<Markup>, String> = match ft {
        FileType::RstFileType => mk_rst,
        FileType::OrgFileType => mk_org,
        FileType::MdFileType | FileType::TreeFileType | FileType::TexFileType | FileType::TypstFileType => mk_md,
        FileType::AgdaFileType => unreachable!("handled above"),
    };
    for c in split_by_markup(tokens) {
        out.extend(chunk(c)?);
    }
    Ok(out)
}

/// `page`: the web page, including headers, rendered.
pub fn page(
    css: &str,
    highlight_occurrences: bool,
    only_code: bool,
    ft: FileType,
    mod_name: &str,
    content: Vec<Markup>,
) -> String {
    let ms = if only_code {
        content
    } else {
        let mut hdr = vec![
            Markup::Leaf { tag: "meta", attrs: vec![("charset", "utf-8".to_owned())] },
            Markup::Parent { tag: "title", attrs: Vec::new(), children: vec![Markup::Text(mod_name.to_owned())] },
            Markup::Leaf { tag: "link", attrs: vec![("rel", "stylesheet".to_owned()), ("href", css.to_owned())] },
        ];
        if highlight_occurrences {
            hdr.push(Markup::Parent {
                tag: "script",
                attrs: vec![
                    ("type", "text/javascript".to_owned()),
                    ("src", OCCURRENCE_HIGHLIGHT_JS_FILE.to_owned()),
                ],
                children: Vec::new(),
            });
        }
        let rest = Markup::Parent {
            tag: "body",
            attrs: Vec::new(),
            children: vec![Markup::Parent {
                tag: "pre",
                attrs: vec![("class", "Agda".to_owned())],
                children: content,
            }],
        };
        // `docTypeHtml`.
        vec![
            Markup::PreEscaped("<!DOCTYPE HTML>\n".to_owned()),
            Markup::Parent {
                tag: "html",
                attrs: Vec::new(),
                children: vec![Markup::Parent { tag: "head", attrs: Vec::new(), children: hdr }, rest],
            },
        ]
    };
    match ft {
        FileType::TreeFileType => render_forester(&ms),
        _ => render_html(&ms),
    }
}

/// `renderSourceFile`: the page for one module.
pub fn render_source_file(
    opts: &HtmlOptions,
    module_name: &str,
    ft: FileType,
    source: &str,
    info: &HighlightingInfo,
) -> Result<String, String> {
    let css = opts.css_file.as_deref().unwrap_or(DEFAULT_CSS_FILE);
    let tokens = token_stream(source, info);
    let only_code = highlight_only_code(opts.highlight, ft);
    let contents = code(only_code, ft, &tokens)?;
    Ok(page(css, opts.highlight_occurrences, only_code, ft, module_name, contents))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uri_encoding_is_network_uri_encode() {
        assert_eq!(uri_encode("Agda.Builtin.Nat.html"), "Agda.Builtin.Nat.html");
        assert_eq!(uri_encode("%41.html"), "%2541.html");
        assert_eq!(uri_encode("∀"), "%E2%88%80");
        assert_eq!(uri_encode("a b"), "a%20b");
    }

    #[test]
    fn paths_combine_as_filepath_does() {
        assert_eq!(combine_path("html", "A.html"), "html/A.html");
        assert_eq!(combine_path("html/", "A.html"), "html/A.html");
        assert_eq!(combine_path("", "A.html"), "A.html");
    }

    #[test]
    fn markup_escapes_as_blaze_does() {
        let m = vec![Markup::Parent {
            tag: "a",
            attrs: vec![("id", "1".to_owned()), ("class", "Comment".to_owned())],
            children: vec![Markup::Text("-- <&>\"'".to_owned())],
        }];
        assert_eq!(render_html(&m), "<a id=\"1\" class=\"Comment\">-- &lt;&amp;&gt;&quot;&#39;</a>");
        assert_eq!(render_forester(&m), "\\<html:a>[id]{1}[class]{Comment}{-- <&>\"'}");
    }

    #[test]
    fn literate_chunks_split_on_markup() {
        let t = |pos, s: &str, a: Option<Aspect>| TokenInfo {
            pos,
            text: s.to_owned(),
            aspects: Aspects { aspect: a, ..Aspects::default() },
        };
        let toks = vec![
            t(1, "prose\n", Some(Aspect::Background)),
            t(7, "```\n", Some(Aspect::Markup)),
            t(11, "x", Some(Aspect::Keyword)),
            t(12, "```", Some(Aspect::Markup)),
        ];
        let html = render_html(&code(true, FileType::MdFileType, &toks).unwrap());
        assert_eq!(html, "prose\n<pre class=\"Agda\"><a id=\"11\" class=\"Keyword\">x</a></pre>");
    }
}
