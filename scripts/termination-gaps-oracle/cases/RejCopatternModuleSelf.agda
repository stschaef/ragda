-- The neighbour of `AccCopatternModuleSelf`: the earlier clause gives `4`,
-- so `r n .a ≡ 3` is false and `refl` must be rejected.  With `self` built
-- from the right arguments the earlier clause fires and the comparison is
-- `4 = 3`; with it built from the wrong ones nothing fires and the clause is
-- rejected for a different reason.  Either way a rejection; the row pins
-- that making `self` reduce did not make it reduce to the wrong clause.
module RejCopatternModuleSelf where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record R : Set where
  field
    a : Nat
    b : a ≡ 3
open R

module _ (X : Set) (k : Nat) where
  r : Nat → R
  r n .a = k
  r n .b = refl
