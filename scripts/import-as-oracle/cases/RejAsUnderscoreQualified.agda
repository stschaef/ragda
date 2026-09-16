-- `import M as _` binds *nothing*: `whenNothing as` guards the `bindQModule`
-- and the as-clause is present, so `M` does not go into `scopeImports`
-- either.  The case that separates `as _` from no as-clause at all.
module RejAsUnderscoreQualified where
import AsLib as _
q : Set
q = AsLib.A
