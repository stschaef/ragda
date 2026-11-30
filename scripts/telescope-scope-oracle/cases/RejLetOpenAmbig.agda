module RejLetOpenAmbig where

module A (X : Set) where
  postulate A : Set

postulate X : Set

open A X

-- Inside the let both A.A X and A.A Y are in scope (agda: AmbiguousName).
T : (Y : Set) → let open A Y in A → Set
T X _ = X
