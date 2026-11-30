-- The other `IllformedAsClause`: `as` followed by something that is not a
-- name at all.  Same story as `AccAliasQualifiedName` -- `agda` warns,
-- discards the clause and exits 0; this port refuses, and the row records
-- that as an over-rejection.
module AccAliasNotAName where
import AsLib as (Set)
q : AsLib.A
q = AsLib.foo
