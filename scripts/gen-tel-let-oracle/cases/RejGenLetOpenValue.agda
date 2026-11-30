module RejGenLetOpenValue where

open import GTLBase

module M (k : Nat) (open R l renaming (s to s'; two to twice)) (q : Q l) where
  d : Nat
  d = twice + k

-- `twice` is the generalised l doubled, not the parameter k doubled.
bad : (k n : Nat) (q : Q n) → M.d k q ≡ (k + k) + k
bad k n q = refl
