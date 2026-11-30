module RejLamOpenNestedLeak where

module A (X : Set) where
  postulate A : Set

postulate N : Set

T : Set → Set
T = λ (Y : Set) → let open A N in A

postulate g : A
