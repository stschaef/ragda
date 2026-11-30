{-# OPTIONS --rewriting #-}
-- x + z ↦ x, so x + z ≡ s x must still fail.
module RejPlusZeroWrongRhs where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
_+_ : N → N → N
z + n = n
s m + n = s (m + n)
postulate plus0 : ∀ x → x + z ≡ x
{-# REWRITE plus0 #-}
t : ∀ {x} → x + z ≡ s x
t = refl
