{-# OPTIONS --rewriting #-}
-- A pattern variable at a function type is a pattern lambda over a Miller
-- pattern (PLam (PVar f [x])); it matches any function.
module AccHOPatternVar where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
data N : Set where
  z : N
  s : N → N
postulate
  app : (N → N) → N → N
  r : ∀ f x → app f x ≡ f x
{-# REWRITE r #-}
t1 : app s z ≡ s z
t1 = refl
t2 : app (λ y → y) z ≡ z
t2 = refl
t3 : ∀ (g : N → N) → app g z ≡ g z
t3 g = refl
