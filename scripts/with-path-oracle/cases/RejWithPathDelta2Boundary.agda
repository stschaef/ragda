{-# OPTIONS --cubical #-}
-- The twin of AccWithPathDelta2: at `i1` the path must be `false`, and at
-- `i0` it must be the abstracted `P x` (here `false`); `true` is neither.
module RejWithPathDelta2Boundary where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

data ⊥ : Set where

absurd : {A : Set} → ⊥ → A
absurd ()

T : Bool → Set
T true  = ⊥ → ⊥
T false = ⊥

total : (P : Bool → Bool) → ((x : Bool) → T (P x) → ⊥)
      → P ≡ (λ _ → false)
total P never i x with P x | never x
... | false | _ = true
... | true  | n = absurd {A = true ≡ false} (n (λ z → z)) i
