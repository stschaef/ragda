module RejUsingNoEtaPatternValue where

open import UsingBase

-- As AccUsingNoEtaPatternValue, with the fields taken in the wrong order.
record P2 : Set where
  no-eta-equality
  pattern
  constructor mk2
  field
    one : Nat
    two : Nat

first : P2 → Nat
first r using mk2 x y ← r = x

first-β : first (mk2 3 4) ≡ 4
first-β = refl
