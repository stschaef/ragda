module RejGenLetWith where

open import GTLBase

module M (k : Nat) (open R l renaming (two to twice)) (q : Q l) where
  pick : Nat → Nat
  pick zero = twice
  pick (suc m) with m
  ... | zero  = twice + k
  ... | suc j = helper j
    where
    helper : Nat → Nat
    helper i with i
    ... | zero  = twice + l
    ... | suc _ = k

-- In the inner with-clause `twice + l` is `(n + n) + n`.
bad : (k n : Nat) (q : Q n) → M.pick k q 2 ≡ (n + n) + k
bad k n q = refl
