-- At unequal endpoints primEraseEquality is stuck: it is neither refl nor
-- the identity on its proof.  An implementation that returned the proof
-- would accept this.
module RejEraseIsNotId where

open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Erase

postulate
  A : Set
  a b : A
  p : a ≡ b

test : primEraseEquality p ≡ p
test = refl
