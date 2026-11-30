//! Mirrors `Agda.Utils.FileName`.
//!
//! Agda insists on absolute, canonicalised paths everywhere below the
//! interaction layer so that the same file reached by two routes is recognised
//! as one module.  We keep that invariant in the type, and additionally intern
//! the path text so that an `AbsolutePath` is 4 bytes and comparing two is an
//! integer comparison rather than a string walk.

use crate::interner::{intern, Symbol};
use std::path::{Path, PathBuf};

/// A path that is guaranteed absolute.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AbsolutePath(Symbol);

impl AbsolutePath {
    /// Make a path absolute relative to the process's current directory and
    /// canonicalise it if it exists.
    ///
    /// Canonicalisation is best-effort: a path that does not exist yet (an
    /// interface file about to be written, say) is still accepted, matching
    /// `absolute` in the Haskell sources.
    pub fn new(p: impl AsRef<Path>) -> std::io::Result<Self> {
        let p = p.as_ref();
        let abs: PathBuf = if p.is_absolute() {
            p.to_path_buf()
        } else {
            std::env::current_dir()?.join(p)
        };
        let canonical = std::fs::canonicalize(&abs).unwrap_or_else(|_| normalise(&abs));
        Ok(AbsolutePath(intern(&canonical.to_string_lossy())))
    }

    /// Build from a path already known to be absolute, without touching the
    /// file system.  Panics if it is not absolute, since every caller below
    /// the interaction layer relies on the invariant.
    pub fn from_absolute(p: impl AsRef<Path>) -> Self {
        let p = p.as_ref();
        assert!(p.is_absolute(), "AbsolutePath::from_absolute: {p:?} is relative");
        AbsolutePath(intern(&p.to_string_lossy()))
    }

    pub fn as_str(self) -> &'static str {
        self.0.as_str()
    }

    pub fn as_path(self) -> &'static Path {
        Path::new(self.0.as_str())
    }

    /// The final component, without extension, as Agda's `rootName`.
    pub fn root_name(self) -> String {
        self.as_path()
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default()
    }

    pub fn extension(self) -> Option<&'static str> {
        self.as_path().extension().and_then(|s| s.to_str())
    }

    pub fn symbol(self) -> Symbol {
        self.0
    }
}

/// Lexically remove `.` and `..` components.  Used when the file does not
/// exist, so `std::fs::canonicalize` cannot be applied.
fn normalise(p: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

impl std::fmt::Display for AbsolutePath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::fmt::Debug for AbsolutePath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalises_dot_segments() {
        assert_eq!(normalise(Path::new("/a/./b/../c")), PathBuf::from("/a/c"));
    }

    #[test]
    fn absolute_paths_are_pointer_sized() {
        assert_eq!(std::mem::size_of::<AbsolutePath>(), 4);
    }
}
