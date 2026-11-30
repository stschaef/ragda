{-# OPTIONS --rewriting #-}
-- checkNoLhsReduction (Rewriting.hs:410): f (0 + 0) m reduces to f zero m,
-- the same head with a different spine.  compareElims finds the spines equal,
-- so the rule is legal and fires on f zero m.
module AccLhsSameHeadReducedSpine where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
f : Nat → Nat → Nat
f zero zero = 0
f zero (suc m) = 1
f (suc n) m = 2
postulate
  r : (m : Nat) → f (0 + 0) m ≡ 5
{-# REWRITE r #-}
t : (m : Nat) → f zero m ≡ 5
t m = refl
