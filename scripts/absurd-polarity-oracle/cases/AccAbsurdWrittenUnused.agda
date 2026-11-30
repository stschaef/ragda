-- A written absurd clause matches only at its absurd pattern: `k` is Unused.
module AccAbsurdWrittenUnused where
open import AbsBase

g : (k : Nat) (n : Nat) → Fin n → Nat
g k zero    ()
g k (suc n) i = n

test : (k k' n : Nat) (i : Fin n) → g k n i ≡ g k' n i
test k k' n i = refl
