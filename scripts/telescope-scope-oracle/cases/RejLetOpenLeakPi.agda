module RejLetOpenLeakPi where

module A (X : Set) where
  postulate A : Set

postulate N : Set

T : (open A N) → A → Set
T _ = N

postulate g : A
