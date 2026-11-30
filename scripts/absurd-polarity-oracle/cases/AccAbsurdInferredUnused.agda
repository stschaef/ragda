-- The missing case `g k zero i` is absurd (`Fin zero` is empty), so the
-- coverage checker adds the clause `g k zero ()` (Coverage.hs:170-205).  Only
-- its absurd position counts as matched: `k` stays Unused, hence Nonvariant,
-- and conversion skips it.
module AccAbsurdInferredUnused where
open import AbsBase

g : (k : Nat) (n : Nat) → Fin n → Nat
g k (suc n) i = n

test : (k k' n : Nat) (i : Fin n) → g k n i ≡ g k' n i
test k k' n i = refl
