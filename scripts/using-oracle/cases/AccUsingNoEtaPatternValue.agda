module AccUsingNoEtaPatternValue where

open import UsingBase

-- The variables of a let-pattern on a `pattern` record without eta are the
-- projections of the bound value (RecordPatterns.hs:64-98), in field order.
record P2 : Set where
  no-eta-equality
  pattern
  constructor mk2
  field
    one : Nat
    two : Bool

first : P2 → Nat
first r using mk2 x y ← r = x

second : P2 → Bool
second r = let mk2 x y = r in y

first-β : first (mk2 3 true) ≡ 3
first-β = refl

second-β : second (mk2 3 true) ≡ true
second-β = refl

-- On a neutral value they are the projections themselves.
first-n : (r : P2) → first r ≡ P2.one r
first-n r = refl

-- Nested in an eta record.
both : P2 × NoEtaPat → Nat
both p = let (mk2 x y , mkp n) = p in x + n

both-β : both (mk2 3 false , mkp 4) ≡ 7
both-β = refl
