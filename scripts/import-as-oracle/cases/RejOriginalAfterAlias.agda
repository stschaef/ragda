-- `scopeCheckImport` calls `bindQModule` only in the *no* `as` branch, so
-- `import M as L` leaves `M` itself out of `scopeImports`: `M.x` must not
-- resolve.  The wrong-accept twin of `AccAliasQualified`.
module RejOriginalAfterAlias where
import AsLib as L
q : L.A
q = AsLib.foo
