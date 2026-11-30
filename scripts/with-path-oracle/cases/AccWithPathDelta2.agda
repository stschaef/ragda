{-# OPTIONS --cubical #-}
-- `with` in a clause that has an interval (path copattern) variable.  The
-- with-function's type is built by `telePiPath_ Δ₂ b bndry`
-- (`TypeChecking/With.hs:145`): `i` lands in Δ₂ (no with-expression
-- mentions it), so the result is a `PathP` whose endpoints are the parent's
-- `total P never i0 x` and `… i1 x`, normalised (to `P x` and `false`) before
-- the with-expressions are abstracted.  `Cubical.Axiom.Omniscience`'s shape.
module AccWithPathDelta2 where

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
... | false | _ = false
... | true  | n = absurd {A = true ≡ false} (n (λ z → z)) i

-- The endpoints compute.
left : (P : Bool → Bool) (n : (x : Bool) → T (P x) → ⊥) (x : Bool)
     → total P n i0 x ≡ P x
left P n x = λ _ → P x

right : (P : Bool → Bool) (n : (x : Bool) → T (P x) → ⊥) (x : Bool)
      → total P n i1 x ≡ false
right P n x = λ _ → false
