module RejAbsurdMatched where
open import AbsPolBase

-- `g`'s `Fin` argument is matched by the inferred absurd clause, so it is
-- not Nonvariant and `i`, `j` are compared (Fail/Issue3692's shape).
test : (i j : Fin 0) → g 0 i ≡ g 0 j
test i j = refl
