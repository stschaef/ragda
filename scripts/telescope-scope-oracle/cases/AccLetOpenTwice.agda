module AccLetOpenTwice where

module A (X : Set) where
  postulate A : Set

postulate X : Set

T : (Y : Set) → let open A Y in A → Set
T X _ = X

open A X

postulate g : A
