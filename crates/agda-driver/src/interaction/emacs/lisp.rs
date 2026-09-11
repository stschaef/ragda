//! Mirrors `Agda.Interaction.Emacs.Lisp`.
//!
//! Abstract elisp syntax.  Every line the Emacs frontend receives — and so
//! every line of every `test/interaction/*.out` golden file — is one of these,
//! rendered by [`response`].

use agda_syntax::common::pretty::{hsep, parens, pretty_show, text, Doc, Pretty};

/// `Lisp a`: simple Emacs Lisp expressions.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Lisp<A> {
    /// Atom.
    A(A),
    /// Cons cell.
    Cons(Box<Lisp<A>>, Box<Lisp<A>>),
    /// List.
    L(Vec<Lisp<A>>),
    /// Quoted expression.
    Q(Box<Lisp<A>>),
}

impl<A> Lisp<A> {
    /// `Cons`, without the `Box::new` noise at the call sites.
    pub fn cons(a: Lisp<A>, b: Lisp<A>) -> Lisp<A> {
        Lisp::Cons(Box::new(a), Box::new(b))
    }

    /// `Q`, ditto.
    pub fn quote(a: Lisp<A>) -> Lisp<A> {
        Lisp::Q(Box::new(a))
    }
}

impl Lisp<String> {
    /// An atom built from anything displayable.
    pub fn atom(s: impl Into<String>) -> Lisp<String> {
        Lisp::A(s.into())
    }
}

impl<A: Pretty> Pretty for Lisp<A> {
    fn pretty(&self) -> Doc {
        match self {
            Lisp::A(a) => a.pretty(),
            Lisp::Cons(a, b) => parens(hsep([a.pretty(), text("."), b.pretty()])),
            Lisp::L(xs) => parens(hsep(xs.iter().map(Pretty::pretty).collect::<Vec<_>>())),
            Lisp::Q(x) => text("'").beside(x.pretty()),
        }
    }
}

/// `Agda.Utils.String.quote`: wrap in double quotes, turn newlines into `\n`
/// and escape double quotes and backslashes.
///
/// Unlike Haskell's `show`, non-ASCII characters are *not* escaped: the Emacs
/// mode wants `∀`, not `\8704`.
pub fn quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `response`: format a response command.
///
/// Newlines are replaced by spaces so that each command occupies a single
/// line, and a trailing newline is added.
pub fn response(l: &Lisp<String>) -> String {
    let mut s: String = pretty_show(l)
        .chars()
        .map(|c| if c == '\n' { ' ' } else { c })
        .collect();
    s.push('\n');
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    fn a(s: &str) -> Lisp<String> {
        Lisp::atom(s)
    }

    #[test]
    fn an_atom_prints_as_itself() {
        assert_eq!(pretty_show(&a("agda2-status-action")), "agda2-status-action");
    }

    #[test]
    fn a_list_is_parenthesised_and_space_separated() {
        let l = Lisp::L(vec![a("agda2-status-action"), a("\"\"")]);
        assert_eq!(pretty_show(&l), "(agda2-status-action \"\")");
    }

    #[test]
    fn a_cons_cell_uses_a_dot() {
        let l = Lisp::cons(a("last"), a("1"));
        assert_eq!(pretty_show(&l), "(last . 1)");
    }

    #[test]
    fn a_quoted_list_gets_a_leading_tick() {
        let l = Lisp::quote(Lisp::L(vec![a("0"), a("1")]));
        assert_eq!(pretty_show(&l), "'(0 1)");
    }

    #[test]
    fn the_goals_action_golden_line_round_trips() {
        // From test/interaction/Allto.out.
        let l = Lisp::cons(
            Lisp::cons(a("last"), a("1")),
            Lisp::L(vec![
                a("agda2-goals-action"),
                Lisp::quote(Lisp::L(vec![a("0"), a("1")])),
            ]),
        );
        assert_eq!(
            pretty_show(&l),
            "((last . 1) . (agda2-goals-action '(0 1)))"
        );
    }

    #[test]
    fn quote_escapes_only_quotes_backslashes_and_newlines() {
        assert_eq!(quote("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
        // Unlike `show`, non-ASCII goes through untouched.
        assert_eq!(quote("∀"), "\"∀\"");
        assert_eq!(quote(""), "\"\"");
    }

    #[test]
    fn response_replaces_newlines_and_appends_one() {
        let l = Lisp::L(vec![a("x"), a("\"a\nb\"")]);
        assert_eq!(response(&l), "(x \"a b\")\n");
    }
}
