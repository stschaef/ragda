module RejGenLetPlain where

open import GTLBase

module M (k : Nat) (let m = k + l) (q : Q l) (e : m ≡ m) where
  d : Nat
  d = m

-- `m` is `k + l`, not `l + k` (neutral, so no commutativity) nor `k + k`.
bad : (k n : Nat) (q : Q n) → M.d k q refl ≡ n + k
bad k n q = refl
