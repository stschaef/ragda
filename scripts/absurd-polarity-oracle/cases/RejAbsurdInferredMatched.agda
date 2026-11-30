-- Twin of AccAbsurdInferredUnused: the generated absurd clause `g k zero ()`
-- matches on `i` (issue #3692), so `i` is Invariant even though no written
-- clause looks at it, and `refl` must not equate two different `i`s.
module RejAbsurdInferredMatched where
open import AbsBase

g : (k : Nat) (n : Nat) → Fin n → Nat
g k (suc n) i = n

test : (k n : Nat) (i j : Fin n) → g k n i ≡ g k n j
test k n i j = refl
