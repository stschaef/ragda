-- WHICH clause of an extended lambda was selected, asserted by a type.
--
-- The accepting half of a discriminating pair with `RejExtLamWhichClause`.
-- The two files are identical but for which application of `pick` is
-- asserted.
--
-- Both of `pick`'s clauses have a `Bool` body, so a port that picked the
-- WRONG clause -- or dropped the pattern match and always picked the first,
-- or generated the clauses in the reverse order -- still builds a well-typed
-- term, and no type error inside the lambda catches it.  `T` is what catches
-- it: `T true` is inhabited and `T false` is not, so the *value* `pick`
-- reduces to decides whether `unit` checks.
--
-- Together the two files pin the map exactly: clause 1 |-> false (Rej) and
-- clause 2 |-> true (Acc).  A port that always selects clause 2 rejects
-- nothing and ACCEPTS `RejExtLamWhichClause`.
--
-- `Bool`, `Unit` and `Empty` are declared here rather than imported from
-- `Agda.Builtin.*`: `Agda.Builtin.Unit`'s OPTIONS pragma asks for
-- `--no-universe-polymorphism`, which this build records as unhonoured, so
-- importing it rejects the file for a reason that has nothing to do with
-- extended lambdas.
module AccExtLamWhichClause where

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

pick : Bool → Bool
pick = λ { true → false ; false → true }

-- `pick false` is `true` -- so `T (pick false)` is `Unit` -- only if the
-- SECOND clause was selected.
_ : T (pick false)
_ = unit
