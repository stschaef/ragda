module AccLetOpenRecord where

-- test/Succeed/Issue34's shape: the let-opened A must not collide with the
-- record body's own `open A X`.
module A (X : Set) where
  postulate A : Set

T : (X : Set) → let open A X in A → Set
T X _ = X

record B (X : Set) : Set where
  open A X
  field f : A
