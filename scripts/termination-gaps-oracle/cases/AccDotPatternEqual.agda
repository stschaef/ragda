-- `subTerm`'s `equal t (DotP _ t') = t == t'` is *structural* equality
-- (`Termination/TermCheck.hs`, `subTerm`): `~/agda/test/Succeed/
-- SubTermination.agda`'s `hidden`.  The implicit index of the third clause
-- is the dot pattern `.(suc d₁ + d₂)`, which `parseDotP` reads as
-- `suc .(d₁ + d₂)`; the call passes `d₁ + d₂`, structurally the dotted term,
-- so the index decreases.  This port compared arena handles, and the parsed
-- dot term (reduced, in the scratch tier) is never the same handle as the
-- call's argument.
module AccDotPatternEqual where

open import Agda.Builtin.Nat

data Subst : (d : Nat) → Set where
  c₁ : ∀ {d}   → Subst d             → Subst d
  c₂ : ∀ d₁ d₂ → Subst d₁ → Subst d₂ → Subst (suc d₁ + d₂)

postulate
  comp : ∀ {d₁ d₂} → Subst d₁ → Subst d₂ → Subst (d₁ + d₂)

hidden : ∀{d} → Nat → Subst d → Set₁
hidden zero    (c₁ ρ)         = Set
hidden (suc v) (c₁ ρ)         = hidden v ρ
hidden v       (c₂ d₁ d₂ ρ σ) = hidden v (comp ρ σ)
