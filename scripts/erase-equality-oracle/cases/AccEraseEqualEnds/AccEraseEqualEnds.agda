-- The proof is never inspected: at equal endpoints a *postulated* proof
-- still erases to refl.
module AccEraseEqualEnds where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Erase

postulate
  A : Set
  a : A
  p : a ≡ a

test : primEraseEquality p ≡ refl
test = refl
