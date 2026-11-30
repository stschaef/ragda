{-# OPTIONS --rewriting --local-confluence-check #-}
-- checkConfluenceOfClauses (Rules/Def.hs:474): f's clause matches on
-- g zero through a dot pattern, g has a rule, so the clause is checked as a
-- rule against it; the critical pair joins.
module AccLocalClauseDotPattern where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

postulate
  g : Nat → Nat
  g-zero : g zero ≡ zero

{-# REWRITE g-zero #-}

f : (n m : Nat) → n ≡ m → Nat
f n .n refl = suc n

test : f zero (g zero) refl ≡ suc zero
test = refl
