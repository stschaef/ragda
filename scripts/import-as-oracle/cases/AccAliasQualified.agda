-- `import M as L` binds `L`, and `L.x` resolves through it.  The whole point.
module AccAliasQualified where
import AsLib as L
q : L.A
q = L.foo
