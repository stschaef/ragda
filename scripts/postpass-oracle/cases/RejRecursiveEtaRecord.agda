module RejRecursiveEtaRecord where

record L : Set where
  inductive
  eta-equality
  field
    l : L

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

same : (x y : L) → x ≡ y
same x y = refl
