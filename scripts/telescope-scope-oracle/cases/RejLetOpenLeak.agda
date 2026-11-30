module RejLetOpenLeak where

module A (X : Set) where
  postulate A : Set

postulate N : Set

T : let open A N in A → Set
T _ = N

-- The let-opened A.A N is gone here (agda: NotInScope A).
postulate g : A
