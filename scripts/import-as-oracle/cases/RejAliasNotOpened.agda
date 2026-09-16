-- An `import` without `open` brings in no unqualified names, alias or not.
module RejAliasNotOpened where
import AsLib as L
q : L.A
q = foo
