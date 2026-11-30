{-# OPTIONS --rewriting #-}
-- h _Γ = G as bs is postponed until _Γ is known, then the rule fires.  With
-- h still treated as injective, inversion failed it at once
-- (Succeed/Issue8218a).
module AccInjectivityWithRulePostpones where
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
postulate
  T : Set
  _++_ : List T → List T → List T
  G : List T → List T → List T
h : List T → List T
h [] = []
h (x ∷ xs) = x ∷ h xs
postulate
  rew : ∀ xs ys → h (xs ++ ys) ≡ G xs ys
{-# REWRITE rew #-}
postulate
  Exp : List T → Set
  d : ∀ {Γ} → Exp Γ → Exp (h Γ)
t : ∀ {bs} (as : List T) → Exp (as ++ bs) → Exp (G as bs)
t as x = d x
