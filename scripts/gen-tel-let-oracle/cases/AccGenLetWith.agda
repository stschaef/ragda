module AccGenLetWith where

open import GTLBase

-- The copy used from clauses with patterns, a with-clause and a with-clause
-- of a `where` function, in a generalising module.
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

p₀ : (k n : Nat) (q : Q n) → M.pick k q 0 ≡ n + n
p₀ k n q = refl

p₁ : (k n : Nat) (q : Q n) → M.pick k q 1 ≡ (n + n) + k
p₁ k n q = refl

p₂ : (k n : Nat) (q : Q n) → M.pick k q 2 ≡ (n + n) + n
p₂ k n q = refl
