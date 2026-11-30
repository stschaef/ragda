module RejLetOpenNestedLeak where

-- A `let open` nested under a Pi binder without its own `let`: the Pi takes
-- the cheap path (local variables only), the inner `let` restores itself.
module A (X : Set) where
  postulate A : Set

postulate N : Set

T : (Y : Set) → (let open A N in A) → Set
T _ _ = N

postulate g : A
