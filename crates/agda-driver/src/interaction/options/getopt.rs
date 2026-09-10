//! A small `getopt(3)`-style command-line parser, matching Agda's own fork of
//! `System.Console.GetOpt` rather than the stock GHC one.
//!
//! # Deviation from the Haskell original
//!
//! This mirrors `Agda.Utils.GetOpt`, which canonically belongs in
//! `agda_utils::get_opt`; it is defined here because the `agda-utils` crate
//! (which this crate does not own) does not have it yet, and the option
//! parser depends on it. When it lands upstream this module should be
//! deleted and its use sites repointed. Everything below — including the
//! exact wording of error messages and the two-column `usage_info` layout —
//! is transcribed from `Agda.Utils.GetOpt`, itself a fork of GHC's
//! `System.Console.GetOpt` (Sven Panne) with one behavioural change already
//! baked in upstream: **long options are matched exactly, not by unambiguous
//! prefix** (the "Diff to `System.Console.GetOpt`" comment in the original).
//! `agda --version` therefore does *not* accept `--vers`; we reproduce that.
//!
//! `getOpt`'s `a` is instantiated in `super::base` with
//! `Flag<Opts> = Rc<dyn Fn(Opts) -> Result<Opts, String>>`-shaped closures,
//! so an [`OptDescr`] can be matched more than once per parse (e.g. `-v -v`);
//! that is why [`OptDescr`] and [`ArgDescr`] require `A: Clone` wherever a
//! value needs duplicating, and why callers reach for a cheaply-`Clone`able
//! wrapper (`Rc`, not `Box`) around their flag closures.

/// What to do with non-option arguments. `Agda.Utils.GetOpt.ArgOrder`.
pub enum ArgOrder<A> {
    /// Stop option processing at the first non-option.
    RequireOrder,
    /// Freely intersperse options and non-options.
    Permute,
    /// Wrap each non-option into an option via the given function.
    ReturnInOrder(Box<dyn Fn(&str) -> A>),
}

/// Describes whether an option takes an argument, and how the argument is
/// turned into a value of type `A`. `Agda.Utils.GetOpt.ArgDescr`.
pub enum ArgDescr<A> {
    /// No argument expected.
    NoArg(A),
    /// A required argument, plus its placeholder name for the usage text.
    ReqArg(Box<dyn Fn(&str) -> A>, &'static str),
    /// An optional argument, plus its placeholder name for the usage text.
    OptArg(Box<dyn Fn(Option<&str>) -> A>, &'static str),
}

/// The description of a single option. `Agda.Utils.GetOpt.OptDescr`.
pub struct OptDescr<A> {
    /// Short option characters (without the leading `-`).
    pub short: Vec<char>,
    /// Long option strings (without the leading `--`).
    pub long: Vec<&'static str>,
    /// How the option's argument (if any) is parsed.
    pub arg: ArgDescr<A>,
    /// Explanation shown in `usage_info`.
    pub help: String,
}

impl<A> OptDescr<A> {
    pub fn map<B>(self, f: impl Fn(A) -> B + 'static) -> OptDescr<B>
    where
        A: 'static,
    {
        let arg = match self.arg {
            ArgDescr::NoArg(a) => ArgDescr::NoArg(f(a)),
            ArgDescr::ReqArg(g, d) => {
                let f = std::rc::Rc::new(f);
                ArgDescr::ReqArg(Box::new(move |s| f(g(s))), d)
            }
            ArgDescr::OptArg(g, d) => {
                let f = std::rc::Rc::new(f);
                ArgDescr::OptArg(Box::new(move |s| f(g(s))), d)
            }
        };
        OptDescr { short: self.short, long: self.long, arg, help: self.help }
    }
}

/* -------------------------------------------------------------------------- */
/* Usage text                                                                 */
/* -------------------------------------------------------------------------- */

/// Render the usage text for a header and its options, GNU-`getopt`-table
/// style: two aligned columns (short options, long options) followed by the
/// explanation. `usageInfo`.
pub fn usage_info<A>(width: usize, header: &str, opt_descr: &[OptDescr<A>]) -> String {
    let rows: Vec<(String, String, String)> = opt_descr.iter().flat_map(fmt_opt).collect();
    let short_col = rows.iter().map(|(s, _, _)| s.chars().count()).max().unwrap_or(0);
    let long_col = rows.iter().map(|(_, l, _)| l.chars().count()).max().unwrap_or(0);

    let mut out = String::new();
    out.push_str(header);
    out.push('\n');
    for (s, l, d) in &rows {
        out.push_str("  ");
        out.push_str(&pad(&(pad(s, short_col) + "  " + &pad(l, long_col)), width));
        out.push_str("  ");
        out.push_str(d);
        out.push('\n');
    }
    out
}

/// `pad n x = x ++ replicate (n - length x) ' '`, saturating instead of
/// panicking when `x` is already longer than `n` (Haskell's `replicate` with
/// a negative count is silently `[]`).
fn pad(s: &str, n: usize) -> String {
    let len = s.chars().count();
    let mut out = s.to_string();
    out.extend(std::iter::repeat_n(' ', n.saturating_sub(len)));
    out
}

/// One option's contribution to the usage table: `(short column, long
/// column, first line of explanation)`, followed by `("", "", line)` for
/// every subsequent line of a multi-line explanation. `fmtOpt`.
fn fmt_opt<A>(o: &OptDescr<A>) -> Vec<(String, String, String)> {
    let sos_fmt = sep_by(',', o.short.iter().map(|s| fmt_short(&o.arg, *s)));
    let los_fmt = sep_by(',', o.long.iter().map(|l| fmt_long(&o.arg, l)));
    let mut lines = o.help.lines();
    match lines.next() {
        None => vec![(sos_fmt, los_fmt, String::new())],
        Some(first) => {
            let mut rows = vec![(sos_fmt, los_fmt, first.to_string())];
            rows.extend(lines.map(|d| (String::new(), String::new(), d.to_string())));
            rows
        }
    }
}

fn sep_by(ch: char, items: impl Iterator<Item = String>) -> String {
    let items: Vec<String> = items.collect();
    let mut out = String::new();
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(ch);
            out.push(' ');
        }
        out.push_str(item);
    }
    out
}

fn fmt_short<A>(ad: &ArgDescr<A>, so: char) -> String {
    match ad {
        ArgDescr::NoArg(_) => format!("-{so}"),
        ArgDescr::ReqArg(_, d) => format!("-{so} {d}"),
        ArgDescr::OptArg(_, d) => format!("-{so}[{d}]"),
    }
}

fn fmt_long<A>(ad: &ArgDescr<A>, lo: &str) -> String {
    match ad {
        ArgDescr::NoArg(_) => format!("--{lo}"),
        ArgDescr::ReqArg(_, d) => format!("--{lo}={d}"),
        ArgDescr::OptArg(_, d) => format!("--{lo}[={d}]"),
    }
}

/* -------------------------------------------------------------------------- */
/* Parsing                                                                    */
/* -------------------------------------------------------------------------- */

/// Kind of command line argument, internal use only. `OptKind`.
enum OptKind<A> {
    /// A recognised option.
    Opt(A),
    /// An unrecognised option (ambiguous match, unknown flag, ...).
    UnreqOpt(String),
    /// A plain (non-option) argument.
    NonOpt(String),
    /// The `--` end-of-options marker.
    EndOfOpts,
    /// A malformed option (missing/superfluous argument, ambiguous).
    OptErr(String),
}

/// `(options, non-options, error messages)`. `getOpt`.
pub fn get_opt<A: Clone>(
    ordering: ArgOrder<A>,
    opt_descr: &[OptDescr<A>],
    args: &[String],
) -> (Vec<A>, Vec<String>, Vec<String>) {
    let (os, xs, us, mut es) = get_opt_prime(&ordering, opt_descr, args);
    es.extend(us.iter().map(|u| err_unrec(u)));
    (os, xs, es)
}

/// `(options, non-options, unrecognised options, error messages)`. `getOpt'`.
pub fn get_opt_prime<A: Clone>(
    ordering: &ArgOrder<A>,
    opt_descr: &[OptDescr<A>],
    args: &[String],
) -> (Vec<A>, Vec<String>, Vec<String>, Vec<String>) {
    let Some((arg, args_rest)) = args.split_first() else {
        return (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    };
    let (opt, rest) = get_next(arg, args_rest, opt_descr);
    match (opt, ordering) {
        (OptKind::Opt(o), _) => {
            let (mut os, xs, us, es) = get_opt_prime(ordering, opt_descr, &rest);
            os.insert(0, o);
            (os, xs, us, es)
        }
        (OptKind::UnreqOpt(u), _) => {
            let (os, xs, mut us, es) = get_opt_prime(ordering, opt_descr, &rest);
            us.insert(0, u);
            (os, xs, us, es)
        }
        (OptKind::NonOpt(x), ArgOrder::RequireOrder) => {
            let mut xs = vec![x];
            xs.extend(rest);
            (Vec::new(), xs, Vec::new(), Vec::new())
        }
        (OptKind::NonOpt(x), ArgOrder::Permute) => {
            let (os, mut xs, us, es) = get_opt_prime(ordering, opt_descr, &rest);
            xs.insert(0, x);
            (os, xs, us, es)
        }
        (OptKind::NonOpt(x), ArgOrder::ReturnInOrder(f)) => {
            let (mut os, xs, us, es) = get_opt_prime(ordering, opt_descr, &rest);
            os.insert(0, f(&x));
            (os, xs, us, es)
        }
        (OptKind::EndOfOpts, ArgOrder::RequireOrder | ArgOrder::Permute) => {
            (Vec::new(), rest, Vec::new(), Vec::new())
        }
        (OptKind::EndOfOpts, ArgOrder::ReturnInOrder(f)) => {
            (rest.iter().map(|s| f(s)).collect(), Vec::new(), Vec::new(), Vec::new())
        }
        (OptKind::OptErr(e), _) => {
            let (os, xs, us, mut es) = get_opt_prime(ordering, opt_descr, &rest);
            es.insert(0, e);
            (os, xs, us, es)
        }
    }
}

/// Classify the next token. `getNext`.
fn get_next<A: Clone>(arg: &str, rest: &[String], opt_descr: &[OptDescr<A>]) -> (OptKind<A>, Vec<String>) {
    if arg == "--" {
        (OptKind::EndOfOpts, rest.to_vec())
    } else if let Some(ls) = arg.strip_prefix("--") {
        long_opt(ls, rest, opt_descr)
    } else if let Some(tail) = arg.strip_prefix('-').filter(|t| !t.is_empty()) {
        let mut chars = tail.chars();
        let y = chars.next().expect("non-empty by construction");
        short_opt(y, chars.as_str(), rest, opt_descr)
    } else {
        (OptKind::NonOpt(arg.to_string()), rest.to_vec())
    }
}

/// Handle a long option (`--foo`, `--foo=bar`). `longOpt`.
///
/// Diff to the stock `System.Console.GetOpt`: options are matched by exact
/// name, never by unambiguous prefix.
fn long_opt<A: Clone>(ls: &str, rs: &[String], opt_descr: &[OptDescr<A>]) -> (OptKind<A>, Vec<String>) {
    let (opt, arg) = match ls.find('=') {
        Some(i) => (&ls[..i], &ls[i..]), // `arg` keeps the leading '='.
        None => (ls, ""),
    };
    let options: Vec<&OptDescr<A>> = opt_descr.iter().filter(|o| o.long.iter().any(|l| *l == opt)).collect();
    let opt_str = format!("--{opt}");

    match options.as_slice() {
        [_, _, ..] => (OptKind::OptErr(err_ambig(&options, &opt_str)), rs.to_vec()),
        [o] => match (&o.arg, arg) {
            (ArgDescr::NoArg(a), "") => (OptKind::Opt(a.clone()), rs.to_vec()),
            (ArgDescr::NoArg(_), _) => (OptKind::OptErr(err_no_arg(&opt_str)), rs.to_vec()),
            (ArgDescr::ReqArg(_, d), "") => match rs.split_first() {
                None => (OptKind::OptErr(err_req(d, &opt_str)), Vec::new()),
                Some((r, rest)) => (OptKind::Opt((o_req_fn(o))(r)), rest.to_vec()),
            },
            (ArgDescr::ReqArg(_, _), eq) if eq.starts_with('=') => {
                (OptKind::Opt((o_req_fn(o))(&eq[1..])), rs.to_vec())
            }
            (ArgDescr::OptArg(_, _), "") => (OptKind::Opt((o_opt_fn(o))(None)), rs.to_vec()),
            (ArgDescr::OptArg(_, _), eq) if eq.starts_with('=') => {
                (OptKind::Opt((o_opt_fn(o))(Some(&eq[1..]))), rs.to_vec())
            }
            _ => (OptKind::UnreqOpt(format!("--{ls}")), rs.to_vec()),
        },
        [] => (OptKind::UnreqOpt(format!("--{ls}")), rs.to_vec()),
    }
}

fn o_req_fn<'a, A>(o: &'a OptDescr<A>) -> &'a dyn Fn(&str) -> A {
    match &o.arg {
        ArgDescr::ReqArg(f, _) => f.as_ref(),
        _ => unreachable!("o_req_fn called on a non-ReqArg descriptor"),
    }
}

fn o_opt_fn<'a, A>(o: &'a OptDescr<A>) -> &'a dyn Fn(Option<&str>) -> A {
    match &o.arg {
        ArgDescr::OptArg(f, _) => f.as_ref(),
        _ => unreachable!("o_opt_fn called on a non-OptArg descriptor"),
    }
}

/// Handle a short option (`-x`, `-xARG`, or several `-xy` combined).
/// `shortOpt`.
fn short_opt<A: Clone>(y: char, ys: &str, rs: &[String], opt_descr: &[OptDescr<A>]) -> (OptKind<A>, Vec<String>) {
    let options: Vec<&OptDescr<A>> = opt_descr.iter().filter(|o| o.short.contains(&y)).collect();
    let opt_str = format!("-{y}");

    match options.as_slice() {
        [_, _, ..] => (OptKind::OptErr(err_ambig(&options, &opt_str)), rs.to_vec()),
        [o] => match &o.arg {
            ArgDescr::NoArg(a) if ys.is_empty() => (OptKind::Opt(a.clone()), rs.to_vec()),
            ArgDescr::NoArg(a) => {
                let mut rest = vec![format!("-{ys}")];
                rest.extend(rs.iter().cloned());
                (OptKind::Opt(a.clone()), rest)
            }
            ArgDescr::ReqArg(f, d) if ys.is_empty() => match rs.split_first() {
                None => (OptKind::OptErr(err_req(d, &opt_str)), Vec::new()),
                Some((r, rest)) => (OptKind::Opt(f(r)), rest.to_vec()),
            },
            ArgDescr::ReqArg(f, _) => (OptKind::Opt(f(ys)), rs.to_vec()),
            ArgDescr::OptArg(f, _) if ys.is_empty() => (OptKind::Opt(f(None)), rs.to_vec()),
            ArgDescr::OptArg(f, _) => (OptKind::Opt(f(Some(ys))), rs.to_vec()),
        },
        [] if ys.is_empty() => (OptKind::UnreqOpt(opt_str), rs.to_vec()),
        [] => {
            let mut rest = vec![format!("-{ys}")];
            rest.extend(rs.iter().cloned());
            (OptKind::UnreqOpt(opt_str), rest)
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Error formatting                                                           */
/* -------------------------------------------------------------------------- */

fn err_ambig<A>(ods: &[&OptDescr<A>], opt_str: &str) -> String {
    let header = format!("option `{opt_str}' is ambiguous; could be one of:");
    let owned: Vec<OwnedDescrView> = ods.iter().map(|o| OwnedDescrView::from(*o)).collect();
    // `usageInfo 0 header` on the ambiguous candidates; reuse `usage_info` via
    // a lightweight view so we don't need `A: Clone` here.
    usage_info_view(0, &header, &owned)
}

fn err_req(d: &str, opt_str: &str) -> String {
    format!("option `{opt_str}' requires an argument {d}\n")
}

fn err_unrec(opt_str: &str) -> String {
    format!("unrecognized option `{opt_str}'\n")
}

fn err_no_arg(opt_str: &str) -> String {
    format!("option `{opt_str}' doesn't allow an argument\n")
}

/// A `Clone`-free, argument-erased view of an [`OptDescr`], used only to
/// format the "ambiguous option" error (which needs no `A` values, only the
/// option shapes).
struct OwnedDescrView {
    short: Vec<char>,
    long: Vec<&'static str>,
    arg_kind: ArgKindView,
    help: String,
}

enum ArgKindView {
    NoArg,
    ReqArg(&'static str),
    OptArg(&'static str),
}

impl<A> From<&OptDescr<A>> for OwnedDescrView {
    fn from(o: &OptDescr<A>) -> Self {
        let arg_kind = match &o.arg {
            ArgDescr::NoArg(_) => ArgKindView::NoArg,
            ArgDescr::ReqArg(_, d) => ArgKindView::ReqArg(d),
            ArgDescr::OptArg(_, d) => ArgKindView::OptArg(d),
        };
        OwnedDescrView { short: o.short.clone(), long: o.long.clone(), arg_kind, help: o.help.clone() }
    }
}

fn usage_info_view(width: usize, header: &str, opt_descr: &[OwnedDescrView]) -> String {
    let fmt_short = |k: &ArgKindView, so: char| match k {
        ArgKindView::NoArg => format!("-{so}"),
        ArgKindView::ReqArg(d) => format!("-{so} {d}"),
        ArgKindView::OptArg(d) => format!("-{so}[{d}]"),
    };
    let fmt_long = |k: &ArgKindView, lo: &str| match k {
        ArgKindView::NoArg => format!("--{lo}"),
        ArgKindView::ReqArg(d) => format!("--{lo}={d}"),
        ArgKindView::OptArg(d) => format!("--{lo}[={d}]"),
    };
    let mut rows: Vec<(String, String, String)> = Vec::new();
    for o in opt_descr {
        let sos = sep_by(',', o.short.iter().map(|s| fmt_short(&o.arg_kind, *s)));
        let los = sep_by(',', o.long.iter().map(|l| fmt_long(&o.arg_kind, l)));
        let mut lines = o.help.lines();
        match lines.next() {
            None => rows.push((sos, los, String::new())),
            Some(first) => {
                rows.push((sos, los, first.to_string()));
                for d in lines {
                    rows.push((String::new(), String::new(), d.to_string()));
                }
            }
        }
    }
    let short_col = rows.iter().map(|(s, _, _)| s.chars().count()).max().unwrap_or(0);
    let long_col = rows.iter().map(|(_, l, _)| l.chars().count()).max().unwrap_or(0);
    let mut out = String::new();
    out.push_str(header);
    out.push('\n');
    for (s, l, d) in &rows {
        out.push_str("  ");
        out.push_str(&pad(&(pad(s, short_col) + "  " + &pad(l, long_col)), width));
        out.push_str("  ");
        out.push_str(d);
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    fn opt(short: &[char], long: &[&'static str], arg: ArgDescr<String>, help: &str) -> OptDescr<String> {
        OptDescr { short: short.to_vec(), long: long.to_vec(), arg, help: help.to_string() }
    }

    fn args(ss: &[&str]) -> Vec<String> {
        ss.iter().map(|s| s.to_string()).collect()
    }

    fn sample() -> Vec<OptDescr<String>> {
        vec![
            opt(&['v'], &["verbose"], ArgDescr::NoArg("verbose".into()), "be verbose"),
            opt(&['i'], &["include-path"], ArgDescr::ReqArg(Box::new(|s| format!("include:{s}")), "DIR"), "include"),
            opt(&[], &["colour", "color"], ArgDescr::OptArg(Box::new(|s| format!("colour:{s:?}")), "MODE"), "colour"),
        ]
    }

    fn parse(argv: &[&str]) -> (Vec<String>, Vec<String>, Vec<String>) {
        let file_flag: Box<dyn Fn(&str) -> String> = Box::new(|s| format!("file:{s}"));
        get_opt(ArgOrder::ReturnInOrder(file_flag), &sample(), &args(argv))
    }

    #[test]
    fn long_flag_with_equals_and_with_space() {
        let (os, _, es) = parse(&["--include-path=foo"]);
        assert_eq!(os, vec!["include:foo"]);
        assert!(es.is_empty());
        let (os, _, es) = parse(&["--include-path", "foo"]);
        assert_eq!(os, vec!["include:foo"]);
        assert!(es.is_empty());
    }

    #[test]
    fn long_options_do_not_prefix_match() {
        // Agda's fork removes GNU GetOpt's unambiguous-prefix matching.
        let (_, _, es) = parse(&["--verb"]);
        assert_eq!(es, vec!["unrecognized option `--verb'\n".to_string()]);
    }

    #[test]
    fn opt_arg_is_only_recognised_glued_with_equals() {
        let (os, _, _) = parse(&["--colour=always"]);
        assert_eq!(os, vec!["colour:Some(\"always\")"]);
        // Without `=`, the (optional) argument is not consumed: "always"
        // is a separate token, which `ReturnInOrder` turns into a file flag
        // (appended to `os`, not left in `xs` — `ReturnInOrder` never
        // populates `xs`).
        let (os, xs, _) = parse(&["--colour", "always"]);
        assert_eq!(os, vec!["colour:None".to_string(), "file:always".to_string()]);
        assert_eq!(xs, Vec::<String>::new());
    }

    #[test]
    fn short_options_combine_and_take_glued_arguments() {
        let (os, _, _) = parse(&["-v", "-ifoo"]);
        assert_eq!(os, vec!["verbose".to_string(), "include:foo".to_string()]);
    }

    #[test]
    fn end_of_options_marker_stops_interpretation() {
        let (os, xs, _) = parse(&["--", "--verbose"]);
        assert_eq!(xs, Vec::<String>::new());
        assert_eq!(os, vec!["file:--verbose"]);
    }

    #[test]
    fn unknown_long_option_is_an_error_not_a_panic() {
        let (_, _, es) = parse(&["--nope"]);
        assert_eq!(es.len(), 1);
        assert!(es[0].contains("unrecognized option"));
    }

    #[test]
    fn usage_info_matches_the_two_column_layout() {
        let opts = vec![opt(&['v'], &["verbose"], ArgDescr::NoArg(String::new()), "be verbose")];
        let text = usage_info(0, "Header:", &opts);
        assert_eq!(text, "Header:\n  -v  --verbose  be verbose\n");
    }

    #[test]
    fn no_arg_flag_can_be_shared_across_repeated_use() {
        // `A: Clone` lets the same `Flag`-style closure back two matches.
        let f: Rc<dyn Fn(i32) -> i32> = Rc::new(|n| n + 1);
        let descr = vec![OptDescr {
            short: vec!['x'],
            long: vec![],
            arg: ArgDescr::NoArg(f.clone()),
            help: String::new(),
        }];
        let (os, _, _): (Vec<Rc<dyn Fn(i32) -> i32>>, _, _) =
            get_opt(ArgOrder::Permute, &descr, &args(&["-x", "-x"]));
        assert_eq!(os.len(), 2);
        assert_eq!((os[0])(1), 2);
    }
}
