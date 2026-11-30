//! `Agda.Utils.IO.UTF8`.
//!
//! Reading Agda source is not quite `fs::read_to_string`: upstream strips a
//! UTF-8 BOM and normalises every sequence that could be read as a line or
//! paragraph separator to `\n` *before* the lexer sees the text.
//!
//! This matters more than the line numbers it obviously affects.  The layout
//! algorithm keys off `\n`, so a file whose only line terminators are CR --
//! a classic Mac text file -- otherwise lexes as a single line, the offside
//! rule never fires, and the virtual `;`/`}` tokens that close layout blocks
//! are simply never emitted.  A differential run against the reference
//! implementation caught exactly that on `test/Succeed/Mac.agda`.

/// The UTF-8 byte-order mark.
const UTF8_BOM: &[u8] = &[0xEF, 0xBB, 0xBF];

/// `stripUtf8Bom`.
#[inline]
#[must_use]
pub fn strip_utf8_bom(bytes: &[u8]) -> &[u8] {
    match bytes.strip_prefix(UTF8_BOM) {
        Some(rest) => rest,
        None => bytes,
    }
}

/// `convertLineEndings`: normalise every sequence that may be interpreted as a
/// line or paragraph separator to `\n`.
///
/// CR LF collapses to a single `\n`; a lone CR, FF, NEL, LINE SEPARATOR or
/// PARAGRAPH SEPARATOR each become `\n`.  `\n` itself is left alone.
#[must_use]
pub fn convert_line_endings(s: &str) -> String {
    // The common case is a file that needs no conversion at all, and this runs
    // over every byte of every module, so check first and borrow nothing.
    if !s.bytes().any(|b| b == b'\r' || b == 0x0C || b >= 0x80) {
        return s.to_owned();
    }
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            // CR LF -> LF, then a lone CR -> LF.
            '\u{000D}' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                out.push('\n');
            }
            '\u{000C}'   // FF   (form feed)
            | '\u{0085}' // NEL  (next line)
            | '\u{2028}' // LINE SEPARATOR
            | '\u{2029}' // PARAGRAPH SEPARATOR
            => out.push('\n'),
            c => out.push(c),
        }
    }
    out
}

/// `readTextFile`: decode UTF-8 after stripping a BOM, then normalise line
/// endings.  Returns `None` if the bytes are not valid UTF-8, mirroring
/// upstream's `DecodingError`.
#[must_use]
pub fn decode_text(bytes: &[u8]) -> Option<String> {
    let s = std::str::from_utf8(strip_utf8_bom(bytes)).ok()?;
    Some(convert_line_endings(s))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crlf_collapses_to_one_newline() {
        assert_eq!(convert_line_endings("a\r\nb"), "a\nb");
        assert_eq!(convert_line_endings("a\r\n\r\nb"), "a\n\nb");
    }

    #[test]
    fn lone_cr_becomes_newline() {
        // A Mac-style file: without this the layout algorithm sees one line.
        assert_eq!(convert_line_endings("a\rb\rc"), "a\nb\nc");
    }

    #[test]
    fn the_other_separators_become_newlines() {
        for sep in ['\u{000C}', '\u{0085}', '\u{2028}', '\u{2029}'] {
            let mut src = String::from("a");
            src.push(sep);
            src.push('b');
            assert_eq!(convert_line_endings(&src), "a\nb", "separator {sep:?}");
        }
    }

    #[test]
    fn plain_newlines_and_text_are_untouched() {
        assert_eq!(convert_line_endings("a\nb\n"), "a\nb\n");
        assert_eq!(convert_line_endings("λ x → x"), "λ x → x");
        assert_eq!(convert_line_endings(""), "");
    }

    #[test]
    fn bom_is_stripped_only_at_the_start() {
        assert_eq!(strip_utf8_bom(b"\xEF\xBB\xBFx"), b"x");
        assert_eq!(strip_utf8_bom(b"x\xEF\xBB\xBF"), b"x\xEF\xBB\xBF");
        assert_eq!(strip_utf8_bom(b"x"), b"x");
    }

    #[test]
    fn decode_text_does_both() {
        assert_eq!(decode_text(b"\xEF\xBB\xBFa\r\nb").as_deref(), Some("a\nb"));
        assert_eq!(decode_text(b"\xFF\xFE"), None);
    }
}
