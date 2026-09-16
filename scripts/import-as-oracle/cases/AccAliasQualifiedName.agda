-- `as A.B` is `IllformedAsClause` upstream: a *warning*, the clause
-- discarded, and the file checked as if no `as` had been written -- so
-- `AsLib.foo` resolves and `agda` exits 0 (measured: exit 0, one
-- `[IllformedAsClause]` warning).  This port has no such warning, so it
-- refuses the form rather than accept the file with no record of it.  The row
-- is an OVER-REJECT and is meant to be: it pins that the refusal is still
-- there, and it is what would have to change first if the warning is ported.
module AccAliasQualifiedName where
import AsLib as Foo.Bar
q : AsLib.A
q = AsLib.foo
