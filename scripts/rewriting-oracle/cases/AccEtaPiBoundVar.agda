{-# OPTIONS --rewriting #-}
-- NonLinMatch.hs PBoundVar at a type that is a Pi only at match time
-- (A := NN): the bound g against λ x → g x, eta-expanding both
-- (PBoundVar (1+i) (raise 1 ps ++ [PTerm (var 0)])).
module AccEtaPiBoundVar where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
NN : Set
NN = N → N
postulate
  K : (A : Set) → A → N
  H : (A : Set) → (A → N) → Bool
  r : (A : Set) → H A (λ g → K A g) ≡ true
{-# REWRITE r #-}
t : H NN (λ g → K NN (λ x → g x)) ≡ true
t = refl
