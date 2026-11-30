module RejReducing where
-- An INJECTIVE function that reduces: the equation is `⊤ ≡ ⊤` after
-- reduction, not `g A₁ ≡ g A₂`, so injectivity is not used.
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit

g : Set → Set
g _ = ⊤

{-# INJECTIVE g #-}

test : {A₁ A₂ : Set} → g A₁ ≡ g A₂ → A₁ ≡ A₂
test refl = refl
