//! ragda's `--rich-messages` (`docs/rich-messages.md`): the info buffer's
//! layout, after the printers are done.  No counterpart upstream; nothing
//! here runs unless the flag is on
//! ([`agda_syntax::common::pretty::rich_messages`]).
//!
//! * Every section header gets a region with the `section` aspect, the
//!   section's name its note: agda's delimiter lines (`———— Context ———`,
//!   `———— Constraints ———`, `———— Error ———`, …) and the `Goal:`, `Have:`
//!   and `Elaborates to:` labels.  `*All Goals*` gets a `———— Goals ———`
//!   line of its own above the goals.
//! * A constraint listed twice is listed once.
//! * A region whose definition site this port does not know
//!   ([`agda_tc::interaction::abs_to_con::UNKNOWN_DEF_SITE_NOTE`]) loses
//!   the note: in rich mode the buffer is shown without that click target
//!   rather than refused.

use agda_syntax::common::pretty::{section_aspects, AnnText};

/// The em dash of agda's `delimiter`.
const DASH: char = '\u{2014}';

/// `header`'s buffer `t`, laid out for `--rich-messages`.
pub fn rich_info(header: &str, t: &AnnText) -> AnnText {
    let mut t = t.clone();
    for (_, _, a) in t.ann.iter_mut() {
        if a.note == agda_tc::interaction::abs_to_con::UNKNOWN_DEF_SITE_NOTE {
            a.note.clear();
        }
    }
    let mut lines = t.lines();
    if header.starts_with("*All") {
        let first = lines.first().map(|l| l.text.as_str()).unwrap_or("");
        if first.starts_with('?') || first.starts_with('_') {
            lines.insert(0, AnnText::plain(crate::interaction::emacs_top::delimiter("Goals")));
        }
    }
    let lines = if header == "*Constraints*" { dedup_entries(lines) } else { dedup_constraint_sections(lines) };
    let mut out = Vec::with_capacity(lines.len());
    for mut l in lines {
        if let Some(name) = delimiter_name(&l.text) {
            let n = l.text.chars().count();
            l.annotate_range(0, n, section_aspects(&name));
        } else {
            for label in ["Goal", "Have", "Elaborates to"] {
                if l.text.starts_with(&format!("{label}:")) {
                    l.annotate_range(0, label.chars().count() + 1, section_aspects(label));
                }
            }
        }
        out.push(l);
    }
    AnnText::join(&out, "\n")
}

/// The name in one of agda's `delimiter` lines: four em dashes, a space,
/// the name, a space, em dashes.
pub fn delimiter_name(line: &str) -> Option<String> {
    let rest = line.strip_prefix("\u{2014}\u{2014}\u{2014}\u{2014} ")?;
    let name = rest.trim_end_matches(DASH).strip_suffix(' ')?;
    (!name.is_empty() && rest.ends_with(DASH)).then(|| name.to_owned())
}

/// The lines in the `Constraints` sections of a buffer with each repeated
/// constraint dropped ([`dedup_entries`]).
fn dedup_constraint_sections(lines: Vec<AnnText>) -> Vec<AnnText> {
    let mut out = Vec::with_capacity(lines.len());
    let mut section: Vec<AnnText> = Vec::new();
    let mut in_constraints = false;
    for l in lines {
        if let Some(name) = delimiter_name(&l.text) {
            if in_constraints {
                out.extend(dedup_entries(std::mem::take(&mut section)));
            }
            in_constraints = name == "Constraints";
            out.push(l);
        } else if in_constraints {
            section.push(l);
        } else {
            out.push(l);
        }
    }
    out.extend(dedup_entries(section));
    out
}

/// `lines` with every entry (a line that is not indented and the indented
/// lines after it) that repeats an earlier one, text and regions alike,
/// dropped.
pub fn dedup_entries(lines: Vec<AnnText>) -> Vec<AnnText> {
    let mut entries: Vec<Vec<AnnText>> = Vec::new();
    for l in lines {
        match entries.last_mut() {
            Some(e) if l.text.starts_with(' ') => e.push(l),
            _ => entries.push(vec![l]),
        }
    }
    let mut seen: Vec<&Vec<AnnText>> = Vec::new();
    let mut out = Vec::new();
    for e in &entries {
        let blank = e.iter().all(|l| l.text.is_empty());
        if !blank && seen.contains(&e) {
            continue;
        }
        seen.push(e);
        out.extend(e.iter().cloned());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::aspect::OtherAspect;

    fn sections(t: &AnnText) -> Vec<(String, String)> {
        t.ann
            .iter()
            .filter(|(_, _, a)| a.other_aspects.contains(&OtherAspect::Section))
            .map(|(s, e, a)| (t.text.chars().skip(*s).take(e - s).collect(), a.note.clone()))
            .collect()
    }

    #[test]
    fn delimiters_are_recognised() {
        let d = crate::interaction::emacs_top::delimiter("Constraints");
        assert_eq!(delimiter_name(&d).as_deref(), Some("Constraints"));
        assert_eq!(delimiter_name("x : A"), None);
        assert_eq!(delimiter_name("\u{2014}\u{2014}\u{2014}\u{2014}"), None);
    }

    #[test]
    fn goal_buffers_get_section_headers() {
        let text = format!(
            "Goal: A\nHave: B\n{}\nx : A",
            crate::interaction::emacs_top::delimiter("Context")
        );
        let t = rich_info("*Goal type etc.*", &AnnText::plain(text.clone()));
        assert_eq!(t.text, text);
        let s = sections(&t);
        assert_eq!(s[0], ("Goal:".to_owned(), "Goal".to_owned()));
        assert_eq!(s[1], ("Have:".to_owned(), "Have".to_owned()));
        assert_eq!(s[2].1, "Context");
        assert_eq!(s.len(), 3);
    }

    #[test]
    fn all_goals_gets_a_goals_header() {
        let t = rich_info("*All Goals*", &AnnText::plain("?0 : A\n?1 : B"));
        let d = crate::interaction::emacs_top::delimiter("Goals");
        assert_eq!(t.text, format!("{d}\n?0 : A\n?1 : B"));
        assert_eq!(sections(&t), vec![(d, "Goals".to_owned())]);
        let t = rich_info("*All Done*", &AnnText::plain(""));
        assert_eq!(t.text, "");
    }

    #[test]
    fn repeated_constraints_are_dropped() {
        let c = crate::interaction::emacs_top::delimiter("Constraints");
        let text = format!("Goal: A\n{c}\n_1 = B\n  (blocked)\n_2 = C\n_1 = B\n  (blocked)\n_2 = C");
        let t = rich_info("*Goal type etc.*", &AnnText::plain(text));
        assert_eq!(t.text, format!("Goal: A\n{c}\n_1 = B\n  (blocked)\n_2 = C"));
        let t = rich_info("*Constraints*", &AnnText::plain("a = b\nc = d\na = b"));
        assert_eq!(t.text, "a = b\nc = d");
    }

    #[test]
    fn lines_outside_constraints_are_kept() {
        let text = "x : A\nx : A";
        let t = rich_info("*Context*", &AnnText::plain(text));
        assert_eq!(t.text, text);
    }
}
