-- Shared prelude for the cubical `Partial` left-hand-side (`splitPartial`)
-- oracle.  Spliced into every fixture in this suite, so that an `Acc*`/`Rej*`
-- twin differs only in its body.
--
-- `Agda.Primitive.Cubical` gives `primIMin`/`primIMax`/`primINeg` but no
-- notation, so the interval operators are defined here rather than pulled from
-- the cubical library (which this port does not have).

open import Agda.Primitive.Cubical
  renaming ( primIMin to _∧_
           ; primIMax to _∨_
           ; primINeg to ~_
           )

-- The which-value discriminator.  A `Partial` system typechecks whichever
-- branch it picks, so a fixture that only says "this system is well-typed"
-- cannot see a branch swap.  `1=1` applies a partial element at the face
-- `i1`, and giving the two branches `Unit` and `Empty` makes `unit` typecheck
-- against exactly one of them -- so the fixture reports WHICH branch fired.

data Unit : Set where
  unit : Unit

data Empty : Set where

1=1 : IsOne i1
1=1 = itIsOne
