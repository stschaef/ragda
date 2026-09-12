-- The cubical prelude, *imported*.
--
-- It has to be an import rather than an inline copy: `agda` loads
-- `Agda.Primitive.Cubical` for every file (`importPrimitiveModules`), so a
-- second `{-# BUILTIN INTERVAL I #-}` is `[DuplicateBuiltinBinding]` and the
-- whole suite would measure that instead of the interval.  Each binary uses
-- its own prim library: `agda` its data directory, `ragda` the `-i` the
-- runner passes, which is how `scripts/score.sh` runs it too.
open import Agda.Primitive.Cubical

-- The observation.  `I` lives in `IUniv`, so no equality type applies to an
-- interval expression directly; a family indexed by `I` is what turns "did
-- `primIMin i0 x` reduce to `i0`?" into a conversion the checker must decide,
-- and the `Acc`/`Rej` pair then pins *which* endpoint it reduced to.  That is
-- the `T true = Unit ; T false = Empty` technique of `lhs-unify-oracle.sh`,
-- moved to the interval.
postulate Q : I → Set
postulate x y : I

-- `use j q` forces `q : Q j`.  Every case is `postulate _ : use <endpoint> q`
-- for a `q : Q <expression>`, so the file the oracle checks contains **no
-- function definition at all**.
--
-- That was not stylistic.  `--cubical` implies `--without-K`, and this port's
-- `TerminationPolicy::unreadable` used to refuse any *definition* under
-- `--without-K`, because `setResultMask` and `argumentMasksForPath` were
-- unported and their absence would have made the checker more accepting.  A
-- case written as `f : Q a → Q b ; f q = q` was refused at exit 86 whatever
-- the interval did, and the whole suite would have been blind.
--
-- Those two are now ported (`termination::term_check::masks`), so the
-- constraint is gone.  Postulates are kept anyway: they have no call graph, so
-- this shape measures the lattice and only the lattice.
postulate use : (j : I) → Q j → Set
