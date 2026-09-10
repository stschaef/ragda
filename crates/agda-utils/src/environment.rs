//! Mirrors `Agda.Utils.Environment`.
//!
//! Expands `~` (home directory, only when leading) and `$VAR`/`${VAR}`
//! environment-variable references in a string, e.g. for config file paths
//! like `~/.agda/defaults` or `$AGDA_DIR/lib`.
//!
//! # Deviation from the Haskell original
//!
//! `expandEnvironmentVariables :: String -> IO String` (reads the process
//! environment and home directory, then expands) is split into a pure
//! function, [`expand_vars`], taking the environment and home directory as
//! plain arguments, plus a thin IO-performing wrapper,
//! [`expand_environment_variables`], that calls [`std::env::vars`] and
//! [`std::env::var`]`("HOME")`. This makes the interesting logic
//! (tokenising and substituting) unit-testable without touching the real
//! environment, which is exactly why upstream factors `expandVars` out as a
//! separate pure function too — this port keeps that split, just surfacing
//! it in the public API instead of leaving it module-private.
//!
//! Unlike Haskell's `getHomeDirectory` (which consults the platform's
//! notion of home, including on Windows), [`expand_environment_variables`]
//! reads the `HOME` environment variable directly; every platform this
//! toolchain currently targets sets it, and pulling in a directories crate
//! for the Windows case is not worth it until this port targets Windows.
//! `EnvVars` (a plain association list in Haskell) is represented as any
//! `IntoIterator<Item = (&str, &str)>`, which a caller gets by borrowing
//! from `std::env::vars()`'s output.
//!
//! Upstream tokenises into an intermediate `[Token]` list first (merging
//! adjacent literal-text tokens as it goes) and only concatenates at the
//! end. This port skips the intermediate list and writes substituted text
//! directly into an output `String` as it scans, which is both simpler and
//! removes any need for the merging step (there is nothing left to merge
//! once every fragment is appended eagerly).

/// Tokenises and substitutes `~` (leading only) and `$VAR`/`${VAR}` in `s`,
/// against `home` and the variable bindings in `env`. `Agda.Utils.Environment.expandVars`.
pub fn expand_vars<'a>(
    home: &str,
    env: impl IntoIterator<Item = (&'a str, &'a str)>,
    s: &str,
) -> String {
    let env: Vec<(&str, &str)> = env.into_iter().collect();
    let lookup = |name: &str| env.iter().find(|(k, _)| *k == name).map(|(_, v)| *v);

    let mut out = String::with_capacity(s.len());
    let mut rest = s;

    // `~` is recognised as home only at the very start of the string.
    if let Some(after) = rest.strip_prefix("~/") {
        out.push_str(home);
        out.push('/');
        rest = after;
    } else if let Some(after) = rest.strip_prefix("\\~") {
        out.push('~');
        rest = after;
    }

    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix("$$") {
            out.push('$');
            rest = after;
            continue;
        }
        if let Some(after_dollar) = rest.strip_prefix('$') {
            if let Some(after_brace) = after_dollar.strip_prefix('{') {
                match after_brace.find('}') {
                    Some(end) => {
                        if let Some(v) = lookup(&after_brace[..end]) {
                            out.push_str(v);
                        }
                        rest = &after_brace[end + 1..];
                        continue;
                    }
                    // Unterminated '{': abort, matching upstream's `[Str $ "${" ++ s]`.
                    None => {
                        out.push_str("${");
                        out.push_str(after_brace);
                        return out;
                    }
                }
            }
            let is_ident_start =
                after_dollar.starts_with('_') || after_dollar.starts_with(|c: char| c.is_alphabetic());
            if is_ident_start {
                let end = after_dollar
                    .char_indices()
                    .find(|(_, c)| *c != '_' && !c.is_alphanumeric())
                    .map(|(i, _)| i)
                    .unwrap_or(after_dollar.len());
                if let Some(v) = lookup(&after_dollar[..end]) {
                    out.push_str(v);
                }
                rest = &after_dollar[end..];
                continue;
            }
            // A bare `$` not followed by an identifier or `{`: literal.
            out.push('$');
            rest = after_dollar;
            continue;
        }
        // One ordinary character.
        let ch = rest.chars().next().expect("rest is non-empty");
        out.push(ch);
        rest = &rest[ch.len_utf8()..];
    }
    out
}

/// `expandEnvironmentVariables`: expand `~`/`$VAR`/`${VAR}` in `s` against
/// the current process environment and `$HOME`.
pub fn expand_environment_variables(s: &str) -> String {
    let home = std::env::var("HOME").unwrap_or_default();
    let env: Vec<(String, String)> = std::env::vars().collect();
    expand_vars(&home, env.iter().map(|(k, v)| (k.as_str(), v.as_str())), s)
}

/// `expandEnvVarTelescope`: expand a telescope of environment-variable
/// bindings, where each value may refer to variables defined earlier in the
/// list.
pub fn expand_env_var_telescope(home: &str, bindings: &[(String, String)]) -> Vec<(String, String)> {
    let mut acc: Vec<(String, String)> = Vec::with_capacity(bindings.len());
    for (var, val) in bindings {
        let expanded = expand_vars(home, acc.iter().map(|(k, v)| (k.as_str(), v.as_str())), val);
        acc.push((var.clone(), expanded));
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tilde_is_expanded_only_at_the_start() {
        assert_eq!(expand_vars("/home/me", [], "~/foo"), "/home/me/foo");
        assert_eq!(expand_vars("/home/me", [], "foo~/bar"), "foo~/bar");
    }

    #[test]
    fn escaped_tilde_is_literal() {
        assert_eq!(expand_vars("/home/me", [], "\\~/foo"), "~/foo");
    }

    #[test]
    fn dollar_var_and_braced_var_are_substituted() {
        let env = [("FOO", "bar"), ("BAZ", "qux")];
        assert_eq!(expand_vars("/h", env, "$FOO"), "bar");
        assert_eq!(expand_vars("/h", env, "${FOO}"), "bar");
        assert_eq!(expand_vars("/h", env, "$FOO/$BAZ"), "bar/qux");
        assert_eq!(expand_vars("/h", env, "pre_${FOO}_post"), "pre_bar_post");
    }

    #[test]
    fn unbound_variable_expands_to_empty() {
        assert_eq!(expand_vars("/h", [], "$NOPE"), "");
    }

    #[test]
    fn doubled_dollar_is_a_literal_dollar() {
        assert_eq!(expand_vars("/h", [], "$$FOO"), "$FOO");
    }

    #[test]
    fn unterminated_brace_is_passed_through_literally() {
        assert_eq!(expand_vars("/h", [], "${FOO"), "${FOO");
    }

    #[test]
    fn telescope_lets_later_entries_see_earlier_ones() {
        let bindings = vec![
            ("A".to_string(), "1".to_string()),
            ("B".to_string(), "$A-2".to_string()),
        ];
        let expanded = expand_env_var_telescope("/h", &bindings);
        assert_eq!(
            expanded,
            vec![("A".to_string(), "1".to_string()), ("B".to_string(), "1-2".to_string())]
        );
    }

    #[test]
    fn plain_text_is_unchanged() {
        assert_eq!(expand_vars("/h", [], "no variables here"), "no variables here");
    }
}
