//! Import directives: what you may say when shuffling names between name
//! spaces, i.e. in `import`, `namespace` and `open` declarations.

use super::fixity::Fixity;
use super::keyword_range::KwRange;
use super::pretty::{empty, fsep, hsep, parens, punctuate, semi, sep, text, Doc, Pretty};
use super::support::Null;
use crate::position::{fuse_ranges, HasRange, KillRange, Range};

/// The things you are allowed to say in an `import`, `namespace` or `open`
/// declaration.
///
/// # Deviation from the Haskell original
///
/// The field `impRenaming` is called `renaming` here (the porting rules drop
/// the type prefix from field names) and `importDirRange` is `range`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ImportDirective<N, M> {
    pub range: Range,
    pub using: Using<N, M>,
    pub hiding: HidingDirective<N, M>,
    pub renaming: RenamingDirective<N, M>,
    /// Only for `open`: exports the opened names from the current module.  This
    /// is the range of the `public` keyword.
    pub public_open: Option<KwRange>,
}

/// The `hiding` clause of an import directive.
pub type HidingDirective<N, M> = Vec<ImportedName<N, M>>;

/// The `renaming` clause of an import directive.
pub type RenamingDirective<N, M> = Vec<Renaming<N, M>>;

/// The default directive is `private`: use everything, but do not export.
pub fn default_import_dir<N, M>() -> ImportDirective<N, M> {
    ImportDirective {
        range: Range::None,
        using: Using::UseEverything,
        hiding: Vec::new(),
        renaming: Vec::new(),
        public_open: None,
    }
}

impl<N, M> Default for ImportDirective<N, M> {
    fn default() -> Self {
        default_import_dir()
    }
}

impl<N, M> ImportDirective<N, M> {
    /// `mappend`: concatenate the clauses and fuse the ranges.
    pub fn append(self, other: ImportDirective<N, M>) -> ImportDirective<N, M> {
        ImportDirective {
            range: self.range.fuse(&other.range),
            using: self.using.append(other.using),
            hiding: {
                let mut h = self.hiding;
                h.extend(other.hiding);
                h
            },
            renaming: {
                let mut r = self.renaming;
                r.extend(other.renaming);
                r
            },
            public_open: self.public_open.or(other.public_open),
        }
    }
}

/// `null` holds when everything is imported unchanged: no names are hidden or
/// renamed.  Note that it says nothing about `public_open`.
impl<N, M> Null for ImportDirective<N, M> {
    fn null(&self) -> bool {
        matches!(self.using, Using::UseEverything) && self.hiding.is_empty() && self.renaming.is_empty()
    }
}

impl<N, M> ImportDirective<N, M> {
    /// `null`, as an inherent method, so that call sites need not have the
    /// [`Null`] trait in scope.
    pub fn is_null(&self) -> bool {
        <Self as Null>::null(self)
    }
}

/// `isDefaultImportDir` implies `null`, but not the other way round.
pub fn is_default_import_dir<N, M>(dir: &ImportDirective<N, M>) -> bool {
    dir.null() && dir.public_open.is_none()
}

/// The `using` clause of an import directive.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum Using<N, M> {
    /// No `using` clause given.
    #[default]
    UseEverything,
    /// `using` the specified names.
    Using(Vec<ImportedName<N, M>>),
}

impl<N, M> Using<N, M> {
    /// `mappend`.
    pub fn append(self, other: Using<N, M>) -> Using<N, M> {
        match (self, other) {
            (Using::UseEverything, u) => u,
            (u, Using::UseEverything) => u,
            (Using::Using(mut xs), Using::Using(ys)) => {
                xs.extend(ys);
                Using::Using(xs)
            }
        }
    }
}

impl<N, M> Null for Using<N, M> {
    fn null(&self) -> bool {
        matches!(self, Using::UseEverything)
    }
}

impl<N, M> Using<N, M> {
    /// `null`, as an inherent method, so that call sites need not have the
    /// [`Null`] trait in scope.
    pub fn is_null(&self) -> bool {
        <Self as Null>::null(self)
    }

    /// `mapUsing`, as a method: apply `f` to the list of imported names, if
    /// there is one.
    pub fn map_using<N2, M2>(
        self,
        f: impl FnOnce(Vec<ImportedName<N, M>>) -> Vec<ImportedName<N2, M2>>,
    ) -> Using<N2, M2> {
        map_using(f, self)
    }
}

/// `mapUsing`.
pub fn map_using<N1, M1, N2, M2>(
    f: impl FnOnce(Vec<ImportedName<N1, M1>>) -> Vec<ImportedName<N2, M2>>,
    u: Using<N1, M1>,
) -> Using<N2, M2> {
    match u {
        Using::UseEverything => Using::UseEverything,
        Using::Using(xs) => Using::Using(f(xs)),
    }
}

/// An imported name can be a module or a defined name.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ImportedName<N, M> {
    /// Imported module name of type `M`.
    ImportedModule(M),
    /// Imported name of type `N`.
    ImportedName(N),
}

/// `fromImportedName`, for the case where both name types coincide.
pub fn from_imported_name<A>(x: ImportedName<A, A>) -> A {
    match x {
        ImportedName::ImportedModule(x) => x,
        ImportedName::ImportedName(x) => x,
    }
}

/// `setImportedName`: replace the payload, keeping the module/name tag.
pub fn set_imported_name<A>(x: ImportedName<A, A>, y: A) -> ImportedName<A, A> {
    match x {
        ImportedName::ImportedName(_) => ImportedName::ImportedName(y),
        ImportedName::ImportedModule(_) => ImportedName::ImportedModule(y),
    }
}

/// Like `partitionEithers`: the names first, then the modules.
pub fn partition_imported_names<N, M>(xs: Vec<ImportedName<N, M>>) -> (Vec<N>, Vec<M>) {
    let mut ns = Vec::new();
    let mut ms = Vec::new();
    for x in xs {
        match x {
            ImportedName::ImportedName(n) => ns.push(n),
            ImportedName::ImportedModule(m) => ms.push(m),
        }
    }
    (ns, ms)
}

/// A single `renaming` clause.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Renaming<N, M> {
    /// Rename from this name.
    pub from: ImportedName<N, M>,
    /// To this one.  Must be of the same kind as `from`.
    pub to: ImportedName<N, M>,
    /// New fixity of `to`, if given.
    pub fixity: Option<Fixity>,
    /// The range of the `to` keyword, retained for highlighting purposes.
    pub to_range: Range,
}

/* -------------------------------------------------------------------------- */
/* HasRange                                                                   */
/* -------------------------------------------------------------------------- */

impl<N, M> HasRange for ImportDirective<N, M> {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl<N: HasRange, M: HasRange> HasRange for Using<N, M> {
    fn range(&self) -> Range {
        match self {
            Using::Using(xs) => fuse_ranges(xs.iter().map(HasRange::range)),
            Using::UseEverything => Range::None,
        }
    }
}

impl<N: HasRange, M: HasRange> HasRange for Renaming<N, M> {
    fn range(&self) -> Range {
        self.from.range().fuse(&self.to.range())
    }
}

impl<N: HasRange, M: HasRange> HasRange for ImportedName<N, M> {
    fn range(&self) -> Range {
        match self {
            ImportedName::ImportedName(x) => x.range(),
            ImportedName::ImportedModule(x) => x.range(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* KillRange                                                                  */
/* -------------------------------------------------------------------------- */

impl<N: KillRange, M: KillRange> KillRange for ImportDirective<N, M> {
    fn kill_range(self) -> Self {
        ImportDirective {
            range: Range::None,
            using: self.using.kill_range(),
            hiding: self.hiding.kill_range(),
            renaming: self.renaming.kill_range(),
            // The flag is kept, but its keyword range is emptied.
            public_open: self.public_open.map(|_| KwRange::empty()),
        }
    }
}

impl<N: KillRange, M: KillRange> KillRange for Using<N, M> {
    fn kill_range(self) -> Self {
        match self {
            Using::Using(xs) => Using::Using(xs.kill_range()),
            Using::UseEverything => Using::UseEverything,
        }
    }
}

impl<N: KillRange, M: KillRange> KillRange for Renaming<N, M> {
    fn kill_range(self) -> Self {
        Renaming {
            from: self.from.kill_range(),
            to: self.to.kill_range(),
            fixity: self.fixity.kill_range(),
            to_range: Range::None,
        }
    }
}

impl<N: KillRange, M: KillRange> KillRange for ImportedName<N, M> {
    fn kill_range(self) -> Self {
        match self {
            ImportedName::ImportedModule(n) => ImportedName::ImportedModule(n.kill_range()),
            ImportedName::ImportedName(n) => ImportedName::ImportedName(n.kill_range()),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Pretty                                                                     */
/* -------------------------------------------------------------------------- */

/// `parens (fsep (punctuate ";" (map pretty xs)))`, the shape every clause of
/// an import directive is printed in.
fn semicolon_list<'a, T: Pretty + 'a>(xs: impl IntoIterator<Item = &'a T>) -> Doc {
    parens(fsep(punctuate(
        semi(),
        xs.into_iter().map(Pretty::pretty),
    )))
}

impl<N: Pretty, M: Pretty> Pretty for ImportDirective<N, M> {
    fn pretty(&self) -> Doc {
        sep([
            if self.public_open.is_some() {
                text("public")
            } else {
                empty()
            },
            self.using.pretty(),
            if self.hiding.is_empty() {
                empty()
            } else {
                text("hiding").beside_sp(semicolon_list(&self.hiding))
            },
            if self.renaming.is_empty() {
                empty()
            } else {
                hsep([text("renaming"), semicolon_list(&self.renaming)])
            },
        ])
    }
}

impl<N: Pretty, M: Pretty> Pretty for Using<N, M> {
    fn pretty(&self) -> Doc {
        match self {
            Using::UseEverything => empty(),
            Using::Using(xs) => text("using").beside_sp(semicolon_list(xs)),
        }
    }
}

impl<N: Pretty, M: Pretty> Pretty for ImportedName<N, M> {
    fn pretty(&self) -> Doc {
        match self {
            ImportedName::ImportedName(a) => a.pretty(),
            ImportedName::ImportedModule(b) => text("module").beside_sp(b.pretty()),
        }
    }
}

impl<N: Pretty, M: Pretty> Pretty for Renaming<N, M> {
    fn pretty(&self) -> Doc {
        hsep([
            self.from.pretty(),
            text("to"),
            match &self.fixity {
                None => empty(),
                Some(x) => x.pretty(),
            },
            // The `module` keyword is deliberately not printed for the target.
            match &self.to {
                ImportedName::ImportedName(a) => a.pretty(),
                ImportedName::ImportedModule(b) => b.pretty(),
            },
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Dir = ImportDirective<u8, u8>;

    #[test]
    fn the_default_directive_is_null_and_default() {
        let d: Dir = default_import_dir();
        assert!(d.null());
        assert!(is_default_import_dir(&d));
    }

    #[test]
    fn a_public_open_is_null_but_not_default() {
        let d = Dir {
            public_open: Some(KwRange::empty()),
            ..default_import_dir()
        };
        assert!(d.null());
        assert!(!is_default_import_dir(&d));
    }

    #[test]
    fn appending_concatenates_the_clauses() {
        let a = Dir {
            using: Using::Using(vec![ImportedName::ImportedName(1)]),
            hiding: vec![ImportedName::ImportedName(2)],
            ..default_import_dir()
        };
        let b = Dir {
            using: Using::Using(vec![ImportedName::ImportedName(3)]),
            hiding: vec![ImportedName::ImportedName(4)],
            public_open: Some(KwRange::empty()),
            ..default_import_dir()
        };
        let c = a.append(b);
        assert_eq!(
            c.using,
            Using::Using(vec![
                ImportedName::ImportedName(1),
                ImportedName::ImportedName(3)
            ])
        );
        assert_eq!(c.hiding.len(), 2);
        assert!(c.public_open.is_some());
        assert!(!c.null());
    }

    #[test]
    fn use_everything_is_the_unit_of_using() {
        let u = Using::Using(vec![ImportedName::<u8, u8>::ImportedName(1)]);
        assert_eq!(Using::UseEverything.append(u.clone()), u);
        assert_eq!(u.clone().append(Using::UseEverything), u);
        assert!(Using::<u8, u8>::UseEverything.null());
    }

    #[test]
    fn imported_names_partition_into_names_and_modules() {
        let xs = vec![
            ImportedName::ImportedName(1u8),
            ImportedName::ImportedModule(2u8),
            ImportedName::ImportedName(3u8),
        ];
        let (ns, ms) = partition_imported_names(xs);
        assert_eq!(ns, vec![1, 3]);
        assert_eq!(ms, vec![2]);
        assert_eq!(from_imported_name(ImportedName::ImportedModule(7u8)), 7);
        assert_eq!(
            set_imported_name(ImportedName::ImportedModule(7u8), 8),
            ImportedName::ImportedModule(8)
        );
    }

    #[test]
    fn printing_renders_the_clauses() {
        use super::super::pretty::pretty_show;
        let d = Dir {
            using: Using::Using(vec![ImportedName::ImportedName(1)]),
            hiding: vec![ImportedName::ImportedModule(2)],
            public_open: Some(KwRange::empty()),
            ..default_import_dir()
        };
        assert_eq!(pretty_show(&d), "public using (1) hiding (module 2)");
        let r = Renaming {
            from: ImportedName::ImportedName(1u8),
            to: ImportedName::ImportedModule(2u8),
            fixity: None,
            to_range: Range::None,
        };
        assert_eq!(pretty_show(&r), "1 to 2");
        assert_eq!(pretty_show(&Dir::default()), "");
    }
}
