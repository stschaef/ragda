-- Twin of AccEtaContractPiType with a lambda whose binder and argument
-- disagree on hiding: `λ z → x {z}` is not `x` (etaLam's sameHiding), so the
-- meta's spine is not a pattern and agda reports it unsolved.
module RejEtaContractHiddenLam where

data _≡_ {A : Set} (a : A) : A → Set where
  refl : a ≡ a

postulate A C : Set

test : let X : (A → C) → (A → C)
           X = _
       in (x : {_ : A} → C) → X (λ z → x {z}) ≡ (λ z → x {z})
test x = refl
