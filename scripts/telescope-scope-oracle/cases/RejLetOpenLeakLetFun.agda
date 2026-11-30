module RejLetOpenLeakLetFun where

module A (X : Set) where
  postulate A : Set

postulate N : Set

T : Set → Set
T = let f : Set → Set
        f x = let open A x in A
    in f

postulate g : A
