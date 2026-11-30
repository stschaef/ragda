{-# OPTIONS --cubical-compatible #-}
module RejIsEmptyCubCompatIndexed where

data P (A : Set₁) : A → Set₁ where
  p : ∀ x → P A x

data D : Set → Set₁ where
  d : ∀ A → D A

-- P (D A) (d A) is inhabited: the absurd pattern must be rejected.
r : ∀ A → P (D A) (d A) → Set
r A ()
