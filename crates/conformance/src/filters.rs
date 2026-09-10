//! Upstream's "this test is disabled" lists, ported verbatim.
//!
//! `test/Main.hs:57-63` collects `RegexFilter`s and hands them to
//! `TM.defaultMain1`, which uses `checkRF False` as the *is-disabled* predicate
//! (`tasty-silver-3.3.2/Test/Tasty/Silver/{Interactive.hs:92-97,Filter.hs:100-122}`).
//! So an entry here means: disable every test whose tasty path matches this
//! unanchored POSIX regex. See `docs/TEST-SUITES.md` §1.8.
//!
//! # Deviation from the Haskell original
//!
//! `regex-tdfa` is a full POSIX engine; every pattern in these lists is a
//! literal with optional `.*` holes and an optional trailing `$`, so
//! [`matches`] implements exactly that much and rejects anything richer at
//! startup (`self_check`).

/// Why a case is disabled, and under which upstream list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilterSet {
    /// Needs an Agda built with `-fdebug` (verbosity output in the golden).
    FDebug,
    /// Shells out to GHC/node/an external program.
    Exec,
    /// Needs latex/ICU/the standard library.
    SystemDeps,
    /// Needs extra setup performed by the Makefile.
    MakefileSetup,
    /// Disabled upstream unconditionally.
    Always,
}

impl FilterSet {
    pub fn as_str(self) -> &'static str {
        match self {
            FilterSet::FDebug => "fdebug",
            FilterSet::Exec => "exec",
            FilterSet::SystemDeps => "system-deps",
            FilterSet::MakefileSetup => "makefile-setup",
            FilterSet::Always => "always-disabled",
        }
    }
}

pub struct Filter {
    pub set: FilterSet,
    pub pattern: &'static str,
}

/// Match a tasty test path against one of upstream's patterns.
///
/// Supported syntax, which is all the lists use: literal text, `.*`, and a
/// trailing `$`. Matching is unanchored (`R.matchTest`).
pub fn matches(pattern: &str, path: &str) -> bool {
    let anchored_end = pattern.ends_with('$');
    let pat = if anchored_end {
        &pattern[..pattern.len() - 1]
    } else {
        pattern
    };
    let parts: Vec<&str> = pat.split(".*").collect();
    // Try every start offset (unanchored search).
    for start in 0..=path.len() {
        if !path.is_char_boundary(start) {
            continue;
        }
        let mut pos = start;
        let mut ok = true;
        for (i, part) in parts.iter().enumerate() {
            if i == 0 {
                if !path[pos..].starts_with(part) {
                    ok = false;
                    break;
                }
                pos += part.len();
            } else if part.is_empty() {
                // trailing `.*`
                pos = path.len();
            } else {
                match path[pos..].find(part) {
                    Some(off) => pos += off + part.len(),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if ok && (!anchored_end || pos == path.len()) {
            return true;
        }
    }
    false
}

/// Look up the first matching filter, if any.
pub fn disabled_by(
    path: &str,
    active: &[FilterSet],
    repo_mikan: bool,
) -> Option<(FilterSet, &'static str)> {
    let table: &[Filter] = if repo_mikan { MIKAN } else { AGDA };
    table
        .iter()
        .find(|f| active.contains(&f.set) && matches(f.pattern, path))
        .map(|f| (f.set, f.pattern))
}

macro_rules! filters {
    ($($set:ident : $($pat:literal),* ;)*) => {
        &[ $( $( Filter { set: FilterSet::$set, pattern: $pat }, )* )* ]
    };
}

/// `$AGDA/test/**`. Sources:
/// `Succeed/Tests.hs:43-89,92-96,100-127`, `Fail/Tests.hs:104-123,127-132`,
/// `Compiler/Tests.hs:79-106,110-124,128-132`, `LibSucceed/Tests.hs:21-23`,
/// `LaTeXAndHTML/Tests.hs:50-51,54-56,60-62`.
pub static AGDA: &[Filter] = filters! {
    FDebug:
        "Succeed/Issue1809", "Succeed/Issue5730", "Succeed/Issue1701II", "Succeed/Issue1407",
        "Succeed/ForcedConstructorPattern", "Succeed/Issue2292", "Succeed/Issue4016",
        "Succeed/Issue2434", "Succeed/NotProjectionLike", "Succeed/Issue5989",
        "Succeed/Issue2717", "Succeed/Issue7286", "Succeed/Issue778b",
        "Succeed/Issue1597/Main2", "Succeed/RepeatedCase", "Succeed/Issue6298-d",
        "Succeed/Issue1770", "Succeed/Issue578", "Succeed/Issue2300", "Succeed/Issue882a",
        "Succeed/Issue1009", "Succeed/Issue3933", "Succeed/Issue5506", "Succeed/Issue1595",
        "Succeed/Issue365", "Succeed/Issue1914", "Succeed/Issue2257b", "Succeed/Issue1344",
        "Succeed/Issue4148", "Succeed/CheckIApplyConfluenceOnlyWhenCubical",
        "Succeed/OpaqueImport/C", "Succeed/OpaqueImport/B", "Succeed/OpaqueImport/A",
        "Succeed/Issue2223-constraints-in-frontmatter", "Succeed/Issue4211",
        "Succeed/Issue3971", "Succeed/Issue1740", "Succeed/Issue4020",
        "Fail/Issue3590-2", "Fail/IndexInference", "Fail/DebugWith", "Fail/ImpossibleVerbose",
        "Fail/ConstructorHeadedPointlessForRecordPatterns", "Fail/Issue3590-1",
        "Fail/Issue1303", "Fail/ImpossibleVerboseReduceM", "Fail/Issue2018debug",
        "Fail/Issue1963DisplayWithPostfixCopattern", "Fail/Optimised-open", "Fail/Issue4175",
        "Compiler/simple/UnusedArguments", "Compiler/simple/EraseRefl",
        "Compiler/simple/InlineRecursive", "Compiler/simple/Word",
        "Compiler/simple/CompileNumbers", "Compiler/simple/CaseOnCase",
        "Compiler/simple/CompareNat", "Compiler/simple/CompileCatchAll";
    Exec:
        "Succeed/CompileBuiltinListWarning", "Succeed/ExecAgda", "Succeed/ForeignPragma",
        "Succeed/GHCInfixConstructor", "Succeed/InlineCompiled", "Succeed/Issue1988",
        "Succeed/Issue2248", "Succeed/Issue2908", "Succeed/Issue2909-5",
        "Succeed/Issue2909-6", "Succeed/Issue2913", "Succeed/Issue2916", "Succeed/Issue2953",
        "Succeed/Issue296", "Succeed/Issue3536", "Succeed/Issue3545", "Succeed/Issue3651",
        "Succeed/Issue3731", "Succeed/Issue7943", "Succeed/Issue867",
        "Succeed/Options-in-right-order", "Succeed/ParseErrorGHCPragma",
        "Succeed/WErrorOverride",
        "Fail/Issue2248_COMPILED_TYPE", "Fail/DuplicateExecutable";
    SystemDeps:
        "LaTeXAndHTML/.*LaTeX/.*", "LaTeXAndHTML/.*/Grapheme.*", "Compiler/.*/with-stdlib";
    MakefileSetup:
        "Succeed/ExecAgda";
    Always:
        "Compiler/MAlonzo_.*/simple/Issue2524", "Compiler/MAlonzo_.*/simple/Issue2918$",
        "Compiler/JS_Optimized/simple/ModuleReexport",
        "Compiler/JS_MinifiedOptimized/simple/ModuleReexport",
        "Compiler/JS_.*/simple/Issue2821", "Compiler/JS_.*/simple/Issue2879-.*",
        "Compiler/JS_.*/simple/Issue2909-.*", "Compiler/JS_.*/simple/Issue2914",
        "Compiler/JS_.*/simple/Issue2918$", "Compiler/JS_.*/simple/Issue3732",
        "Compiler/JS_.*/simple/VecReverseIrr", "Compiler/JS_.*/simple/VecReverseErased";
};

/// `$MIKAN/test/**`. Sources: `mikan:test/Fail/Tests.hs:102-113,117-137`,
/// `mikan:test/Succeed/Tests.hs:42-88`, `mikan:test/Bugs/Tests.hs:22-27`,
/// `mikan:test/CubicalSucceed/Tests.hs:21-26`,
/// `mikan:test/Interaction/Tests.hs:90-95,152-160`.
pub static MIKAN: &[Filter] = filters! {
    FDebug:
        "Succeed/Issue1809", "Succeed/Issue5730", "Succeed/Issue1701II", "Succeed/Issue1407",
        "Succeed/ForcedConstructorPattern", "Succeed/Issue2292", "Succeed/Issue4016",
        "Succeed/Issue2434", "Succeed/NotProjectionLike", "Succeed/Issue5989",
        "Succeed/Issue2717", "Succeed/Issue7286", "Succeed/Issue778b",
        "Succeed/Issue1597/Main2", "Succeed/RepeatedCase", "Succeed/Issue6298-d",
        "Succeed/Issue1770", "Succeed/Issue578", "Succeed/Issue2300", "Succeed/Issue882a",
        "Succeed/Issue1009", "Succeed/Issue3933", "Succeed/Issue5506", "Succeed/Issue1595",
        "Succeed/Issue365", "Succeed/Issue1914", "Succeed/Issue2257b", "Succeed/Issue1344",
        "Succeed/Issue4148", "Succeed/CheckIApplyConfluenceOnlyWhenCubical",
        "Succeed/OpaqueImport/C", "Succeed/OpaqueImport/B", "Succeed/OpaqueImport/A",
        "Succeed/Issue2223-constraints-in-frontmatter", "Succeed/Issue4211",
        "Succeed/Issue3971", "Succeed/Issue1740", "Succeed/Issue4020",
        "Fail/Issue3590-2", "Fail/IndexInference", "Fail/DebugWith", "Fail/ImpossibleVerbose",
        "Fail/ConstructorHeadedPointlessForRecordPatterns", "Fail/Issue3590-1",
        "Fail/Issue1303", "Fail/ImpossibleVerboseReduceM", "Fail/Issue2018debug",
        "Fail/Issue1963DisplayWithPostfixCopattern", "Fail/Optimised-open", "Fail/Issue4175",
        "Bug/Issue8182";
    Exec:
        "Succeed/CompileBuiltinListWarning", "Succeed/ExecAgda", "Succeed/ForeignPragma",
        "Succeed/GHCInfixConstructor", "Succeed/InlineCompiled", "Succeed/Issue1988",
        "Succeed/Issue2248", "Succeed/Issue2908", "Succeed/Issue2909-5",
        "Succeed/Issue2909-6", "Succeed/Issue2913", "Succeed/Issue2916", "Succeed/Issue2953",
        "Succeed/Issue296", "Succeed/Issue3536", "Succeed/Issue3545", "Succeed/Issue3651",
        "Succeed/Issue3731", "Succeed/Issue7943", "Succeed/Issue867",
        "Succeed/Options-in-right-order", "Succeed/ParseErrorGHCPragma",
        "Succeed/WErrorOverride",
        "Fail/Issue2248_COMPILED_TYPE", "Fail/DuplicateExecutable";
    SystemDeps:
        "LaTeXAndHTML/.*LaTeX/.*", "LaTeXAndHTML/.*/Grapheme.*";
    MakefileSetup:
        "Succeed/ExecAgda";
    Always:
        // `mikan:test/CubicalSucceed/Tests.hs:21-26` -- needs the cubical submodule.
        "CubicalSucceed/.*",
        // `mikan:test/Fail/Tests.hs:102-113` -- pathMangleTestFilter.
        "Fail/Issue7912", "Fail/Issue7988", "Fail/LibTooFarDown", "Fail/FileNotFound",
        "Fail/Issue481NonExistentModule", "Fail/ModuleNameDoesntMatchFileName",
        "Fail/RegionWrongModule",
        // `mikan:test/Interaction/Tests.hs:90-95,152-160`.
        "Interaction/Issue3000", "Interaction/Scripts/Issue641", "Interaction/Scripts/Issue4828";
};

/// Every pattern in the tables must be expressible by [`matches`].
pub fn self_check() -> Result<(), String> {
    for table in [AGDA, MIKAN] {
        for f in table {
            let body = f.pattern.strip_suffix('$').unwrap_or(f.pattern);
            for ch in body.chars() {
                if "[]()|+?{}^\\".contains(ch) {
                    return Err(format!(
                        "filter pattern {:?} uses regex syntax the harness does not implement",
                        f.pattern
                    ));
                }
            }
            if body.contains('.') {
                // `.` only legal as part of `.*`
                let mut it = body.char_indices().peekable();
                while let Some((i, c)) = it.next() {
                    if c == '.' && body[i + 1..].chars().next() != Some('*') {
                        return Err(format!(
                            "filter pattern {:?} contains a bare `.` wildcard",
                            f.pattern
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_substring() {
        assert!(matches("Succeed/Issue1809", "/all/Succeed/Issue1809"));
        assert!(!matches("Succeed/Issue1809", "/all/Succeed/Issue180"));
        // `matchTest` is unanchored, so a pattern that is a prefix of a longer
        // test name *does* match it; upstream lives with that, and so must we,
        // since the disable lists were written against those semantics.
        assert!(matches("Succeed/Issue4211", "/all/Succeed/Issue4211b"));
    }

    #[test]
    fn wildcards() {
        assert!(matches(
            "Compiler/JS_.*/simple/Issue2879-.*",
            "/all/Compiler/JS_CJS_Optimized/simple/Issue2879-1"
        ));
        assert!(matches(
            "Compiler/.*/with-stdlib",
            "/all/Compiler/MAlonzo_Lazy/with-stdlib/AllStdLib"
        ));
        assert!(!matches(
            "Compiler/JS_.*/simple/Issue2914",
            "/all/Compiler/MAlonzo_Lazy/simple/Issue2914"
        ));
    }

    #[test]
    fn end_anchor() {
        assert!(matches(
            "Compiler/JS_.*/simple/Issue2918$",
            "/all/Compiler/JS_CJS/simple/Issue2918"
        ));
        assert!(!matches(
            "Compiler/JS_.*/simple/Issue2918$",
            "/all/Compiler/JS_CJS/simple/Issue2918b"
        ));
    }

    #[test]
    fn tables_are_within_the_supported_subset() {
        self_check().unwrap();
    }

    #[test]
    fn lookup_respects_active_sets() {
        assert!(disabled_by("/all/Succeed/Issue1809", &[FilterSet::FDebug], false).is_some());
        assert!(disabled_by("/all/Succeed/Issue1809", &[FilterSet::Exec], false).is_none());
    }
}
