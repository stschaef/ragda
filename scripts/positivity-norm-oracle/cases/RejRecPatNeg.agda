-- Twin of AccRecPatNotMatch: the record pattern's variable is used to the
-- left of an arrow.
module RejRecPatNeg where

open import Agda.Builtin.Nat

data ⊥ : Set where

record _×_ (A B : Set₁) : Set₁ where
  constructor _,_
  field
    fst : A
    snd : B

h : Nat → Set × Set → Set
h zero    (A , B) = A → ⊥
h (suc n) (A , B) = B

data D (n : Nat) : Set where
  c : h n (D n , D n) → D n
