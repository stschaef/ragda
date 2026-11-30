{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PDef at a type that is a Pi only at match time (A := NN):
-- g A x against λ y → g NN z y, eta-expanding both
-- (PDef g (raise 1 ps ++ [PTerm (var 0)])).  NN is a definition so that no
-- sort meta sits under the binder (RejEtaArmAgdaCrashes).
module AccEtaPiDef where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
NN : Set
NN = N → N
postulate
  foo : (A : Set) → A → Bool
  g : (A : Set) → N → A
  r : (x : N) (A : Set) → foo A (g A x) ≡ true
{-# REWRITE r #-}
t : foo NN (λ y → g NN z y) ≡ true
t = refl
