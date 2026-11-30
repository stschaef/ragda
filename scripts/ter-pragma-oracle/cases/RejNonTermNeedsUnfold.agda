module RejNonTermNeedsUnfold where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  field
    a : Bool
    b : a ≡ true
open R

-- The second clause needs the first to fire (`a bla = true`), which a
-- NON_TERMINATING function does not do, even within its own definition.
bla : R
{-# NON_TERMINATING #-}
a bla = true
b bla = refl
