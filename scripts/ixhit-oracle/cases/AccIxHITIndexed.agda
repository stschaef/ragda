{-# OPTIONS --cubical #-}
-- RejIxHITIndexMismatch's family, matched at a variable index (one
-- Solution step per constructor, so the transpX clauses are generated) and
-- at each concrete one (the other constructors are refuted by the indices).
module AccIxHITIndexed where
open import IxHITBase

data W : Bool → Set where
  a  : W true
  b  : W false
  sq : a ≡ a

k : ∀ {x} → W x → Nat
k a = 0
k b = 1
k (sq i) = 0

kt : W true → Nat
kt a = 2
kt (sq i) = 2

kf : W false → Nat
kf b = 3

test : k (sq i0) ≡ 0
test = λ _ → 0

test' : (i : I) → kt (sq i) ≡ 2
test' i = λ _ → 2
