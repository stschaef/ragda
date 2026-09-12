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

-- A family indexed by a *term* of `Q i0`, and two elements to tell apart.
--
-- The interval family `Q` above cannot observe a Kan operation: `primHComp`,
-- `primTransp` and `primComp` return an element of `Q i0`, not an interval
-- expression.  `P` can.  `useP z p` forces `p : P z`, so a case of the form
--
--     postulate p  : P <composition>
--     postulate ok : useP a0 p        -- accepts iff it computed to `a0`
--     postulate ok : useP a1 p        -- must NOT accept
--
-- is a *value* test on what the composition computed to, which is the only
-- kind of test that sees a wrong **face**.  A Kan operation that returned its
-- base where it should return its side produces a perfectly well-typed term of
-- the right type; nothing in a type error, and nothing in a corpus sweep, will
-- ever notice.  The `Acc`/`Rej` pair below is what notices.
postulate a0 a1 : Q i0
postulate P : Q i0 → Set
postulate useP : (z : Q i0) → P z → Set

-- A line in `Q i0`.  `primHComp`'s and `primComp`'s *typing* already forces
-- the system to agree with the base at `i0` (`agda` rejects
-- `primHComp {φ = i1} (λ _ _ → a0) a1` with `[UnequalTerms] a1 /= a0`), so a
-- case that asks which end the composite landed on cannot use two unrelated
-- constants: it has to use one line and compare `f i1` against `f i0`.
postulate f : (i : I) → Q i0

-- `Sub` and `inS`, for the `primSubOut` cases.  `Agda.Builtin.Cubical.Sub` is
-- a separate module from `Agda.Primitive.Cubical`, and importing it is also
-- how the suite checks that this port can *declare* `primSubOut` at all.
open import Agda.Builtin.Cubical.Sub
