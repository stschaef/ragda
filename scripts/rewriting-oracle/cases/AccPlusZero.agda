{-# OPTIONS --rewriting #-}
-- The classic: a rule on a function with clauses fires where they are stuck.
module AccPlusZero where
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
t : ∀ {x} → x + z ≡ x
t = refl
u : ∀ {x} → s x + z ≡ s x
u = refl
