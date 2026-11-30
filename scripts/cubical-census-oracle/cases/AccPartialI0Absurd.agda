{-# OPTIONS --cubical #-}
module AccPartialI0Absurd where

open import Agda.Primitive
open import Agda.Primitive.Cubical

sys3 : Partial i0 Set₁
sys3 = λ { () }

sys4 : ∀ {ℓ} (A : Set ℓ) → Partial i0 A
sys4 A = λ { () }
