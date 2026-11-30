{-# OPTIONS --cubical #-}
-- `T0 =?= primGlue A {φ = ?j} …` is postponed on ?j (Glue.hs:301, `reduced sphi`),
-- and fails once ?j := i0: Glue at i0 is neutral.
module RejGluePhiBlocked where

open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Unit

postulate
  A T0 : Set
  e0 : T0 ≃ A
  f : I → A

data Wrap {X : Set} (x : X) : Set where
  wrap : Wrap x

k : (j : I) → primGlue A {φ = j} (λ _ → T0) (λ _ → e0) → Wrap (f j) → ⊤
k _ _ _ = tt

test : T0 → Wrap (f i0) → ⊤
test t w = k _ t w
