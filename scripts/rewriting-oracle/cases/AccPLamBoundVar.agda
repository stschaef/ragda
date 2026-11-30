{-# OPTIONS --rewriting #-}
-- is-fst (λ x y → x) ↦ true: the body is PBoundVar 1 [], the outer of the
-- two pattern-lambda variables.
module AccPLamBoundVar where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Bool
data N : Set where
  z : N
  s : N → N
postulate
  is-fst : (N → N → N) → Bool
  is-fst-true : is-fst (λ x y → x) ≡ true
{-# REWRITE is-fst-true #-}
t : is-fst (λ a b → a) ≡ true
t = refl
