-- Twin of AccRecPatNotMatch with a no-eta record: its constructor pattern
-- is a proper match (isEtaRecordConstructor is Nothing), so `Mixed`.
module RejNoEtaRecPatMatch where

open import Agda.Builtin.Nat

record _×_ (A B : Set₁) : Set₁ where
  no-eta-equality
  pattern
  constructor _,_
  field
    fst : A
    snd : B

h : Nat → Set × Set → Set
h zero    (A , B) = A
h (suc n) (A , B) = B

data D (n : Nat) : Set where
  c : h n (D n , D n) → D n
