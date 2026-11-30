module RejLetOpenLeakLam where

module A (X : Set) where
  postulate A : Set

postulate N : Set

T : Set → Set₁
T = λ (open A N) (Y : Set) → Set

postulate g : A
