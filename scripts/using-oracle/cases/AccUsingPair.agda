module AccUsingPair where

open import UsingBase

-- `using p ← e` is `let p = e` (Rules/Def.hs usingEqnRHS): no with-function,
-- the variables are projections of e.
swap : {A B : Set} → A × B → B × A
swap p using a , b ← p = b , a

closed : swap (pair true 3) ≡ pair 3 true
closed = refl

-- Definitionally a pair of projections, also on a neutral argument.
open' : {A B : Set} (p : A × B) → swap p ≡ pair (snd p) (fst p)
open' p = refl

-- Nested pattern, several equations, later ones seeing earlier variables.
nest : Nat × Nat × Nat → Nat
nest t using a , b , c ← t | s ← a + b | u , v ← pair s c = u * v

nest-ok : nest (1 , 2 , 4) ≡ 12
nest-ok = refl
