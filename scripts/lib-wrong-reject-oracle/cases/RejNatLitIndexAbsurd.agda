-- A literal pattern meeting a constructor-headed index (updateProblemEqs,
-- `p <- expandLitPattern p`, Rules/LHS.hs:224), and a literal absurd index.
module RejNatLitIndexAbsurd where

open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Equality

data Is : ℕ → Set where
  is0 : Is 0
  is2 : Is 2

h : (n : ℕ) → Is n → ℕ
h 0 is0 = 5
h 2 is2 = 7

test : h 2 is2 ≡ 7
test = refl

data ⊥ : Set where

k : Is 2 → ⊥
k ()
