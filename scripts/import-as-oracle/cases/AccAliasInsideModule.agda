-- The control for `RejAliasNotReexported`: an `import` inside a nested module
-- is legal, and the alias is visible there.  Without this row that case would
-- "reject" for a reason with nothing to do with the access level.
module AccAliasInsideModule where
module Inner where
  import AsLib as L
  q : L.A
  q = L.foo
