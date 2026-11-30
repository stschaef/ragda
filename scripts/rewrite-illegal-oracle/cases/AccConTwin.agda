{-# OPTIONS --rewriting #-}
module AccConTwin where
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}
data ⊤' (A : Set) : Set where
  ★ : ⊤' A
postulate
  X Y : Set
  F : Set → Set
  FX : F X ≡ ⊤' X
{-# REWRITE FX #-}
postulate
  G : F X → Set
  G2 : G ★ ≡ Y
{-# REWRITE G2 #-}
test : (y : Y) → G ★
test y = y
