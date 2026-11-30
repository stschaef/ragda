module RejOtherHead where
-- Two different injective heads: no TypeConInjectivity.
open import Agda.Builtin.Equality

postulate
  f h : Set → Set

{-# INJECTIVE f #-}
{-# INJECTIVE h #-}

test : {A₁ A₂ : Set} → f A₁ ≡ h A₂ → A₁ ≡ A₂
test refl = refl
