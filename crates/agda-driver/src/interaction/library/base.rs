//! Mirrors `Agda.Interaction.Library.Base`: the data types for library
//! management -- library names, `.agda-lib` file contents, and the errors
//! and warnings the library machinery can raise.
//!
//! # Deviation from the Haskell original
//!
//! * `FilePath` (`= String` upstream) becomes [`std::path::PathBuf`], the
//!   same choice `agda-driver::interaction::options::types` already makes
//!   for the same reason (see that module's doc comment).
//! * `Text` becomes `String`.
//! * `List2 a` (`Agda.Utils.List2`, not yet ported to `agda_utils`) becomes
//!   the local [`AtLeastTwo`].  When `agda_utils::List2` lands, this should
//!   be deleted in favour of it and every use-site updated.
//! * `E.IOException` becomes the `String` produced by rendering the
//!   corresponding [`std::io::Error`] (upstream's `Agda.Utils.IO.showIOException`
//!   plays the same role); we do not keep the OS error object itself.
//! * The `LibM` / `LibErrorIO` monad stack
//!   (`ExceptT LibErrors (WriterT [LibWarning] (StateT LibState IO))`) is not
//!   ported as a monad.  Its three effects become, respectively: a
//!   `Result<T, LibErrors>` return type, a `Vec<LibWarning>` returned
//!   alongside the result, and an explicit `&mut LibCache` parameter (see
//!   `super::find_project_config` and friends in `super`).
//! * The `Pretty`/`formatLibError` instances become [`std::fmt::Display`]
//!   impls (for the leaf types) and the free functions
//!   [`format_lib_error`]/[`format_lib_errors`] (for the ones that need the
//!   list of installed libraries as extra context, exactly as
//!   `formatLibError` upstream does).  All of the message text below was
//!   checked against `agda` 2.9.0's actual output (see the doc comments on
//!   individual variants/functions).

use std::cmp::Ordering;
use std::path::PathBuf;

use agda_syntax::position::Range;

/* -------------------------------------------------------------------------- */
/* At least two                                                              */
/* -------------------------------------------------------------------------- */

/// At least two elements, mirroring `Agda.Utils.List2.List2`.
///
/// See the module deviation note: `agda_utils` does not port `List2` yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtLeastTwo<T> {
    pub first: T,
    pub second: T,
    pub rest: Vec<T>,
}

impl<T> AtLeastTwo<T> {
    pub fn new(first: T, second: T, rest: Vec<T>) -> Self {
        AtLeastTwo { first, second, rest }
    }

    /// Always at least 2.
    pub fn len(&self) -> usize {
        2 + self.rest.len()
    }

    /// Always `false`: an `AtLeastTwo` is never empty.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        std::iter::once(&self.first)
            .chain(std::iter::once(&self.second))
            .chain(self.rest.iter())
    }

    pub fn into_vec(self) -> Vec<T> {
        let mut v = vec![self.first, self.second];
        v.extend(self.rest);
        v
    }
}

/* -------------------------------------------------------------------------- */
/* Library names                                                             */
/* -------------------------------------------------------------------------- */

/// `LibName`: a symbolic library name, structured into a base name and an
/// optional dotted version suffix, e.g. `mylib-1.2.3`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LibName {
    /// The actual library name.
    pub base: String,
    /// Major, minor, subminor, ... version numbers, all non-negative.  Empty
    /// means "no version suffix".
    pub version: Vec<u64>,
}

impl LibName {
    pub fn new(base: impl Into<String>) -> LibName {
        LibName { base: base.into(), version: Vec::new() }
    }

    /// `null` at type `LibName`.
    pub fn is_null(&self) -> bool {
        self.base.is_empty() && self.version.is_empty()
    }
}

/// `libNameForCurrentDir`: the special name `"."`, indicating that the
/// current directory should count as a project root.
pub fn lib_name_for_current_dir() -> LibName {
    LibName::new(".")
}

/// In comparisons, a missing version number is assumed to be infinity, e.g.
/// `foo > foo-2.2 > foo-2.0.1 > foo-2 > foo-1.0`.
impl Ord for LibName {
    fn cmp(&self, other: &Self) -> Ordering {
        // `versionMeasure (LibName rx vs) = (rx, null vs, vs)`: bool `Ord`
        // has `false < true`, so "has a version" sorts before "has none",
        // matching the example above.
        (&self.base, self.version.is_empty(), &self.version)
            .cmp(&(&other.base, other.version.is_empty(), &other.version))
    }
}

impl PartialOrd for LibName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::fmt::Display for LibName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.base)?;
        if !self.version.is_empty() {
            f.write_str("-")?;
            for (i, v) in self.version.iter().enumerate() {
                if i > 0 {
                    f.write_str(".")?;
                }
                write!(f, "{v}")?;
            }
        }
        Ok(())
    }
}

/// `parseLibName`: split a library name into a base name and version
/// numbers.
///
/// ```text
/// parse_lib_name("foo-1.2.3")    == LibName { base: "foo", version: [1, 2, 3] }
/// parse_lib_name("foo-01.002.3") == LibName { base: "foo", version: [1, 2, 3] }
/// ```
///
/// Note that, because of leading zeros, this is not injective (as upstream).
pub fn parse_lib_name(s: &str) -> LibName {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len();
    // The maximal trailing run of digit-or-dot characters.
    let mut i = n;
    while i > 0 && (chars[i - 1].is_ascii_digit() || chars[i - 1] == '.') {
        i -= 1;
    }
    if i > 0 && chars[i - 1] == '-' {
        let suffix: String = chars[i..].iter().collect();
        if !suffix.is_empty() {
            let parts: Vec<&str> = suffix.split('.').collect();
            if parts.iter().all(|p| !p.is_empty()) {
                let base: String = chars[..i - 1].iter().collect();
                let version: Vec<u64> = parts.iter().map(|p| read_saturating(p)).collect();
                return LibName { base, version };
            }
        }
    }
    LibName { base: s.to_string(), version: Vec::new() }
}

fn read_saturating(digits: &str) -> u64 {
    digits.bytes().fold(0u64, |acc, b| {
        acc.saturating_mul(10).saturating_add(u64::from(b - b'0'))
    })
}

/// `x \`hasMatch\` y`: `x` and `y` have the same base, and either `x` has no
/// version qualifier or the versions also match.
pub fn has_match(x: &LibName, y: &LibName) -> bool {
    x.base == y.base && (x.version == y.version || x.version.is_empty())
}

/// `findLib'`, generalised over the container's element type for testing.
///
/// ```text
/// find_lib_by(|s| s, &parse_lib_name("a"), &["a-1", "a-02", "a-2", "b"].map(parse_lib_name))
///     == [a-1, a-02, a-2]  (as LibNames)
/// ```
///
/// Case 1, `x` unversioned: if `x` is contained in `libs`, that (single,
/// exact) match is returned; otherwise every match with the highest version
/// number is.  Case 2, `x` versioned: every match with the highest version
/// number is returned.
pub fn find_lib_by<'a, T>(lib_name_of: impl Fn(&T) -> &LibName, x: &LibName, libs: &'a [T]) -> Vec<&'a T> {
    let mut matches: Vec<&T> = libs.iter().filter(|l| has_match(x, lib_name_of(l))).collect();
    // `sortBy (flip compare \`on\` libName)`: descending, stable.
    matches.sort_by(|a, b| lib_name_of(b).cmp(lib_name_of(a)));
    match matches.split_first() {
        None => Vec::new(),
        Some((first, rest)) => {
            let mut out = vec![*first];
            for l in rest {
                if lib_name_of(l) == lib_name_of(first) {
                    out.push(*l);
                } else {
                    break;
                }
            }
            out
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Libraries and executables files                                          */
/* -------------------------------------------------------------------------- */

/// `LibrariesFile`: the `libraries` file listing the `.agda-lib` files Agda
/// should know about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibrariesFile {
    /// E.g. `~/.agda/libraries`.
    pub path: PathBuf,
    /// The file might not exist; we still print its assumed location in
    /// error messages.
    pub exists: bool,
}

pub type ExeName = String;
pub type ExeMap = std::collections::BTreeMap<ExeName, PathBuf>;

/// `ExecutablesFile`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutablesFile {
    pub path: PathBuf,
    pub exists: bool,
}

/* -------------------------------------------------------------------------- */
/* Project configuration                                                     */
/* -------------------------------------------------------------------------- */

/// `ProjectConfig`: a file either belongs to a project rooted at a directory
/// containing an `.agda-lib` file, or is part of the default project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProjectConfig {
    Project {
        /// Directory containing the `.agda-lib` file for this project.
        root: PathBuf,
        /// The `.agda-lib` file, relative to `root` (filename only, no
        /// directory).
        agda_lib_file: PathBuf,
        /// How many directories above the Agda file is the `.agda-lib` file
        /// located?
        above: u32,
    },
    Default,
}

impl ProjectConfig {
    /// `lensConfigAbove`, as a functional update: `DefaultProjectConfig`
    /// reports (and silently accepts writes to) an "above" of 0, exactly as
    /// upstream's lens does.
    pub fn map_above(self, f: impl FnOnce(u32) -> u32) -> ProjectConfig {
        match self {
            ProjectConfig::Default => ProjectConfig::Default,
            ProjectConfig::Project { root, agda_lib_file, above } => {
                ProjectConfig::Project { root, agda_lib_file, above: f(above) }
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Options pragmas                                                           */
/* -------------------------------------------------------------------------- */

/// `OptionsPragma`: the options from an `OPTIONS` pragma, or a `.agda-lib`
/// `flags:` field.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct OptionsPragma {
    pub strings: Vec<String>,
    /// The range of the options (not including a keyword like `OPTIONS`).
    pub range: Range,
}

impl OptionsPragma {
    /// `(<>)`: concatenate the options, fusing the ranges.
    pub fn combine(self, other: OptionsPragma) -> OptionsPragma {
        let mut strings = self.strings;
        strings.extend(other.strings);
        OptionsPragma { strings, range: self.range.fuse(&other.range) }
    }
}

/* -------------------------------------------------------------------------- */
/* .agda-lib files                                                           */
/* -------------------------------------------------------------------------- */

/// `AgdaLibFile`: the content of an `.agda-lib` file.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct AgdaLibFile {
    /// The symbolic name of the library.
    pub name: LibName,
    /// Path to this `.agda-lib` file (not its content).
    pub file: PathBuf,
    /// How many directories above the Agda file is the `.agda-lib` file
    /// located?
    pub above: u32,
    /// Roots where to look for the modules of the library.
    pub includes: Vec<PathBuf>,
    /// Dependencies.
    pub depends: Vec<LibName>,
    /// Default pragma options for every file in the library.
    pub pragmas: OptionsPragma,
}

/// `emptyLibFile`.
pub fn empty_lib_file() -> AgdaLibFile {
    AgdaLibFile {
        name: LibName::new(""),
        file: PathBuf::new(),
        above: 0,
        includes: Vec::new(),
        depends: Vec::new(),
        pragmas: OptionsPragma::default(),
    }
}

/* -------------------------------------------------------------------------- */
/* Positions, warnings and errors                                            */
/* -------------------------------------------------------------------------- */

pub type LineNumber = u32;

/// `LibPositionInfo`: which `.agda-lib` file we are reading, and from where
/// in a `libraries` file it came.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibPositionInfo {
    /// Name of the `libraries` file, if this came from one.
    pub lib_file_pos: Option<PathBuf>,
    pub line_num_pos: LineNumber,
    /// The `.agda-lib` file itself.
    pub file_pos: PathBuf,
}

/// `LibWarning'`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LibWarningKind {
    UnknownField(String),
}

/// `LibWarning`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibWarning(pub Option<LibPositionInfo>, pub LibWarningKind);

/// `LibError'`: collected errors while processing library files.
#[derive(Clone, Debug)]
pub enum LibErrorKind {
    /// The user-specified replacement for the default `libraries` file does
    /// not exist.
    LibrariesFileNotFound(PathBuf),
    /// A library name could not be resolved to an `.agda-lib` file.
    LibNotFound(LibrariesFile, LibName),
    /// A library name is defined in several `.agda-lib` files.
    AmbiguousLib(LibName, AtLeastTwo<AgdaLibFile>),
    /// The given project root contains more than one `.agda-lib` file.
    SeveralAgdaLibFiles(PathBuf, AtLeastTwo<PathBuf>),
    /// The `.agda-lib` file could not be parsed.
    LibParseError(LibParseError),
    /// An I/O error occurred reading a file: the caught error's rendered
    /// message, and an explanation of when this occurred.
    ReadError(String, String),
    /// The `executables` file contains duplicate entries: its path, the
    /// duplicated executable's name, and its resolutions.
    DuplicateExecutable(PathBuf, String, AtLeastTwo<(LineNumber, PathBuf)>),
}

/// `LibError`.
#[derive(Clone, Debug)]
pub struct LibError(pub Option<LibPositionInfo>, pub LibErrorKind);

/// `LibParseError`: exceptions thrown by the `.agda-lib` parser.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LibParseError {
    /// An invalid library name, e.g. containing spaces.
    BadLibraryName(String),
    /// I/O error while reading the file: its path, and the rendered error.
    ReadFailure(PathBuf, String),
    /// Missing these mandatory fields.
    MissingFields(agda_utils::List1<String>),
    /// These fields occur more than once.
    DuplicateFields(agda_utils::List1<String>),
    /// At this line, a field name is missing before the `:`.
    MissingFieldName(LineNumber),
    /// At this line, an invalid field name (e.g. containing spaces) is
    /// before the `:`.
    BadFieldName(LineNumber, String),
    /// At this line, the given field is not followed by `:`.
    MissingColonForField(LineNumber, String),
    /// At this line, indented text (content) is not preceded by a field.
    ContentWithoutField(LineNumber),
}

impl LibParseError {
    /// `hasLineNumber`.
    pub fn line_number(&self) -> Option<LineNumber> {
        match self {
            LibParseError::MissingFieldName(l) => Some(*l),
            LibParseError::BadFieldName(l, _) => Some(*l),
            LibParseError::MissingColonForField(l, _) => Some(*l),
            LibParseError::ContentWithoutField(l) => Some(*l),
            _ => None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Library errors, collected                                                 */
/* -------------------------------------------------------------------------- */

/// `LibErrors`: the errors from processing one batch of library files,
/// together with whatever installed libraries were already known (so that
/// `formatLibError`'s "Installed libraries:" hint can be printed even when
/// the batch as a whole failed).
#[derive(Clone, Debug)]
pub struct LibErrors {
    pub installed_libraries: Vec<AgdaLibFile>,
    pub errors: agda_utils::List1<LibError>,
}

/// `LibCache`: cached project configurations and parsed `.agda-lib` files,
/// keyed by canonicalized path.
///
/// # Deviation from the Haskell original
///
/// Upstream threads this through `StateT LibState IO`; here it is an
/// explicit `&mut LibCache` parameter everywhere it is needed (see the
/// module deviation note at the top of this file).
#[derive(Clone, Debug, Default)]
pub struct LibCache {
    pub project_configs: std::collections::HashMap<PathBuf, ProjectConfig>,
    pub agda_lib_files: std::collections::HashMap<PathBuf, AgdaLibFile>,
}

impl LibCache {
    pub fn new() -> LibCache {
        LibCache::default()
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering errors and warnings                                             */
/* -------------------------------------------------------------------------- */

/// A rough approximation of Haskell's `show :: String -> String`: wraps in
/// double quotes and escapes backslashes, double quotes and a couple of
/// common control characters.  Good enough for what this is used on here
/// (field names and single-line strings); it does not replicate every corner
/// of `Show`'s numeric-escape handling for arbitrary control characters.
fn haskell_show_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `singPlural xs "field:" "fields:"` plus `punctuate comma . map (quotes . text)`.
fn list_fields(xs: &agda_utils::List1<String>) -> String {
    let word = if xs.len() == 1 { "field:" } else { "fields:" };
    let items: Vec<String> = xs.iter().map(|s| format!("'{s}'")).collect();
    format!("{word} {}", items.join(", "))
}

/// `Pretty LibParseError`.
///
/// Checked against `agda` 2.9.0's real output for `BadLibraryName`,
/// `BadFieldName` and `MissingColonForField` (including the latter's
/// double space before the quoted field, which comes from a literal
/// trailing space in the Haskell source concatenated with `<+>`'s own
/// space).
impl std::fmt::Display for LibParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LibParseError::BadLibraryName(s) => write!(f, "Bad library name: '{s}'"),
            LibParseError::ReadFailure(file, e) => {
                write!(f, "Failed to read library file {}.\nReason: {e}", file.display())
            }
            LibParseError::MissingFields(xs) => write!(f, "Missing {}", list_fields(xs)),
            LibParseError::DuplicateFields(xs) => write!(f, "Duplicate {}", list_fields(xs)),
            LibParseError::MissingFieldName(_) => write!(f, "Missing field name"),
            LibParseError::BadFieldName(_, s) => write!(f, "Bad field name {}", haskell_show_string(s)),
            LibParseError::MissingColonForField(_, s) => {
                write!(f, "Missing ':' for field  {}", haskell_show_string(s))
            }
            LibParseError::ContentWithoutField(_) => write!(f, "Missing field"),
        }
    }
}

/// `formatLibPositionInfo`.
fn format_lib_position_info(p: &LibPositionInfo, err: &LibParseError) -> String {
    match err {
        LibParseError::ReadFailure(..) => match &p.lib_file_pos {
            Some(lf) => format!("{}:{}:", lf.display(), p.line_num_pos),
            None => String::new(),
        },
        _ => match err.line_number() {
            Some(l) => format!("{}:{}:", p.file_pos.display(), l),
            None => format!("{}:", p.file_pos.display()),
        },
    }
}

/// `prettyInstalledLibraries`:
///
/// ```haskell
/// vcat $ ("Installed libraries:" :) $ map (nest 2) $
///   if null installed then ["(none)"]
///   else [ sep [ pretty $ _libName l, nest 2 $ parens $ text $ _libFile l ] | l <- installed ]
/// ```
///
/// `sep`, so a long path goes on a line of its own.
fn pretty_installed_libraries(installed: &[AgdaLibFile]) -> String {
    use agda_syntax::common::pretty::{nest, parens, render, sep, text, vcat};
    let rows: Vec<_> = if installed.is_empty() {
        vec![nest(2, text("(none)"))]
    } else {
        installed
            .iter()
            .map(|l| {
                nest(
                    2,
                    sep([
                        text(l.name.to_string()),
                        nest(2, parens(text(l.file.display().to_string()))),
                    ]),
                )
            })
            .collect()
    };
    render(&vcat(std::iter::once(text("Installed libraries:")).chain(rows)))
}

/// `Pretty LibError'`.
///
/// Checked against `agda` 2.9.0's real output for `LibNotFound`,
/// `AmbiguousLib` and `SeveralAgdaLibFiles`.
impl std::fmt::Display for LibErrorKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LibErrorKind::LibrariesFileNotFound(path) => {
                write!(f, "Libraries file not found: {}", path.display())
            }
            // `vcat [ hcat [..], sep [ "Add the path to its .agda-lib file
            // to", nest 2 $ text $ "'" ++ lfPath file ++ "'", "to install." ] ]`:
            // one line when it fits.
            LibErrorKind::LibNotFound(file, lib) => {
                use agda_syntax::common::pretty::{nest, render, sep, text, Doc};
                writeln!(f, "Library '{lib}' not found.")?;
                let d: Doc = sep([
                    text("Add the path to its .agda-lib file to"),
                    nest(2, text(format!("'{}'", file.path.display()))),
                    text("to install."),
                ]);
                f.write_str(&render(&d))
            }
            LibErrorKind::AmbiguousLib(lib, tgts) => {
                writeln!(f, "Ambiguous library '{lib}'. Could refer to any one of")?;
                let items: Vec<String> =
                    tgts.iter().map(|l| format!("  {} ({})", l.name, l.file.display())).collect();
                write!(f, "{}", items.join("\n"))
            }
            LibErrorKind::SeveralAgdaLibFiles(root, files) => {
                writeln!(f, "The project root {}", root.display())?;
                writeln!(f, "may contain only one .agda-lib file, but I found several:")?;
                let mut sorted: Vec<&PathBuf> = files.iter().collect();
                sorted.sort();
                let items: Vec<String> = sorted.iter().map(|p| format!("- {}", p.display())).collect();
                write!(f, "{}", items.join("\n"))
            }
            LibErrorKind::LibParseError(e) => write!(f, "{e}"),
            LibErrorKind::ReadError(msg, io_msg) => write!(f, "{msg}\n{io_msg}"),
            LibErrorKind::DuplicateExecutable(exe_file, exe, paths) => {
                writeln!(f, "Duplicate entries for executable '{exe}' in {}:", exe_file.display())?;
                let items: Vec<String> =
                    paths.iter().map(|(ln, fp)| format!("  {ln}: {}", fp.display())).collect();
                write!(f, "{}", items.join("\n"))
            }
        }
    }
}

/// `formatLibError`.
pub fn format_lib_error(installed: &[AgdaLibFile], e: &LibError) -> String {
    let LibError(pos, kind) = e;
    match (pos, kind) {
        (Some(p), LibErrorKind::LibParseError(err)) => {
            format!("{}\n{}", format_lib_position_info(p, err), err)
        }
        (_, LibErrorKind::LibNotFound(..)) => {
            format!("{}\n{}", kind, pretty_installed_libraries(installed))
        }
        _ => kind.to_string(),
    }
}

/// `formatLibErrors`.
pub fn format_lib_errors(errs: &LibErrors) -> String {
    errs.errors
        .iter()
        .map(|e| format_lib_error(&errs.installed_libraries, e))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `Pretty LibWarning'`.
impl std::fmt::Display for LibWarningKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LibWarningKind::UnknownField(s) => write!(f, "Unknown field '{s}'"),
        }
    }
}

/// `Pretty LibWarning`.
impl std::fmt::Display for LibWarning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            None => write!(f, "{}", self.1),
            Some(p) => write!(f, "{}: {}", p.file_pos.display(), self.1),
        }
    }
}

/// `libraryWarningName`.
///
/// # Deviation from the Haskell original
///
/// This requires `agda_driver::interaction::options::warnings::WarningName`
/// (already ported, in a sibling module owned by another agent) to be wired
/// up via `pub mod options;` in `interaction/mod.rs`, which it now is.
pub fn library_warning_name(w: &LibWarning) -> crate::interaction::options::warnings::WarningName {
    match &w.1 {
        LibWarningKind::UnknownField(_) => {
            crate::interaction::options::warnings::WarningName::LibUnknownField
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /* --- LibName ------------------------------------------------------- */

    #[test]
    fn parse_lib_name_examples_from_the_comments() {
        assert_eq!(parse_lib_name("foo-1.2.3"), LibName { base: "foo".into(), version: vec![1, 2, 3] });
        assert_eq!(parse_lib_name("foo-01.002.3"), LibName { base: "foo".into(), version: vec![1, 2, 3] });
        assert_eq!(parse_lib_name("foo"), LibName { base: "foo".into(), version: vec![] });
    }

    #[test]
    fn parse_lib_name_rejects_malformed_suffixes() {
        // Trailing dash with nothing after it: not a version.
        assert_eq!(parse_lib_name("foo-"), LibName::new("foo-"));
        // Empty segment (double dot): not a version.
        assert_eq!(parse_lib_name("foo-1..2"), LibName::new("foo-1..2"));
        // No dash at all.
        assert_eq!(parse_lib_name("foo123"), LibName::new("foo123"));
    }

    #[test]
    fn lib_name_display_round_trips_unversioned() {
        assert_eq!(LibName::new("foo").to_string(), "foo");
        assert_eq!(LibName { base: "foo".into(), version: vec![1, 2, 3] }.to_string(), "foo-1.2.3");
    }

    #[test]
    fn lib_name_ordering_matches_the_doc_comment() {
        // foo > foo-2.2 > foo-2.0.1 > foo-2 > foo-1.0
        let foo = LibName::new("foo");
        let foo_2_2 = parse_lib_name("foo-2.2");
        let foo_2_0_1 = parse_lib_name("foo-2.0.1");
        let foo_2 = parse_lib_name("foo-2");
        let foo_1_0 = parse_lib_name("foo-1.0");
        assert!(foo > foo_2_2);
        assert!(foo_2_2 > foo_2_0_1);
        assert!(foo_2_0_1 > foo_2);
        assert!(foo_2 > foo_1_0);
    }

    #[test]
    fn has_match_examples() {
        let unversioned = parse_lib_name("a");
        let versioned = parse_lib_name("a-1");
        assert!(has_match(&unversioned, &versioned));
        assert!(has_match(&versioned, &versioned));
        assert!(!has_match(&versioned, &parse_lib_name("a-2")));
        assert!(!has_match(&parse_lib_name("b"), &versioned));
    }

    #[test]
    fn find_lib_by_examples_from_the_doc_comment() {
        let libs: Vec<LibName> =
            ["a-1", "a-02", "a-2", "b"].iter().map(|s| parse_lib_name(s)).collect();
        let got: Vec<String> =
            find_lib_by(|n: &LibName| n, &parse_lib_name("a"), &libs).into_iter().map(|n| n.to_string()).collect();
        // Upstream writes this example as `== [ "a-02", "a-2" ]`, but those
        // are the *source strings*, not what the result prints as:
        // `parseLibName` is not injective (its own doc comment says so —
        // leading zeros are dropped), so `a-02` and `a-2` are the same
        // `LibName "a" [2]` and both render as `a-2`.  Two entries, in input
        // order, because `sortBy` is stable and the two compare equal.
        assert_eq!(got, vec!["a-2", "a-2"]);

        let libs2: Vec<LibName> =
            ["a", "a-1", "a-01", "a-2", "b"].iter().map(|s| parse_lib_name(s)).collect();
        let got2: Vec<String> = find_lib_by(|n: &LibName| n, &parse_lib_name("a"), &libs2)
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        assert_eq!(got2, vec!["a"]);

        let got3: Vec<String> = find_lib_by(|n: &LibName| n, &parse_lib_name("a-1"), &libs2)
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        // Upstream writes `[ "a-1", "a-01" ]`; same normalisation as above.
        assert_eq!(got3, vec!["a-1", "a-1"]);

        let got4: Vec<String> = find_lib_by(|n: &LibName| n, &parse_lib_name("c"), &libs2)
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        assert!(got4.is_empty());
    }

    /* --- AtLeastTwo ------------------------------------------------------ */

    #[test]
    fn at_least_two_basics() {
        let a = AtLeastTwo::new(1, 2, vec![3, 4]);
        assert_eq!(a.len(), 4);
        assert_eq!(a.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 4]);
        assert_eq!(a.into_vec(), vec![1, 2, 3, 4]);
    }

    /* --- error/warning text, verified against `agda` 2.9.0 --------------- */

    #[test]
    fn lib_not_found_message_matches_agda() {
        let file = LibrariesFile { path: PathBuf::from("/Users/x/.agda/libraries"), exists: true };
        let e = LibErrorKind::LibNotFound(file, LibName::new("foo"));
        assert_eq!(
            e.to_string(),
            "Library 'foo' not found.\nAdd the path to its .agda-lib file to\n  '/Users/x/.agda/libraries'\nto install."
        );
    }

    #[test]
    fn ambiguous_lib_message_matches_agda() {
        let mut a = empty_lib_file();
        a.name = LibName::new("foo");
        a.file = PathBuf::from("/a/x.agda-lib");
        let mut b = empty_lib_file();
        b.name = LibName::new("foo");
        b.file = PathBuf::from("/b/y.agda-lib");
        let e = LibErrorKind::AmbiguousLib(LibName::new("foo"), AtLeastTwo::new(a, b, vec![]));
        assert_eq!(
            e.to_string(),
            "Ambiguous library 'foo'. Could refer to any one of\n  foo (/a/x.agda-lib)\n  foo (/b/y.agda-lib)"
        );
    }

    #[test]
    fn several_agda_lib_files_message_matches_agda() {
        let e = LibErrorKind::SeveralAgdaLibFiles(
            PathBuf::from("/proj"),
            AtLeastTwo::new(PathBuf::from("b.agda-lib"), PathBuf::from("a.agda-lib"), vec![]),
        );
        assert_eq!(
            e.to_string(),
            "The project root /proj\nmay contain only one .agda-lib file, but I found several:\n- a.agda-lib\n- b.agda-lib"
        );
    }

    #[test]
    fn bad_library_name_message_matches_agda() {
        assert_eq!(LibParseError::BadLibraryName("Main Extra".into()).to_string(), "Bad library name: 'Main Extra'");
    }

    #[test]
    fn bad_field_name_message_matches_agda() {
        assert_eq!(
            LibParseError::BadFieldName(2, "weird field".into()).to_string(),
            "Bad field name \"weird field\""
        );
    }

    #[test]
    fn missing_colon_message_has_the_double_space_agda_produces() {
        assert_eq!(
            LibParseError::MissingColonForField(1, "name Main".into()).to_string(),
            "Missing ':' for field  \"name Main\""
        );
    }

    #[test]
    fn parse_error_with_position_renders_on_two_lines_like_agda() {
        let pos = LibPositionInfo { lib_file_pos: None, line_num_pos: 2, file_pos: PathBuf::from("a.agda-lib") };
        let err = LibError(Some(pos), LibErrorKind::LibParseError(LibParseError::BadFieldName(2, "weird field".into())));
        assert_eq!(format_lib_error(&[], &err), "a.agda-lib:2:\nBad field name \"weird field\"");
    }

    #[test]
    fn unknown_field_warning_message_matches_agda() {
        let pos = LibPositionInfo { lib_file_pos: None, line_num_pos: 1, file_pos: PathBuf::from("a.agda-lib") };
        let w = LibWarning(Some(pos), LibWarningKind::UnknownField("unknownfield".into()));
        assert_eq!(w.to_string(), "a.agda-lib: Unknown field 'unknownfield'");
    }
}
