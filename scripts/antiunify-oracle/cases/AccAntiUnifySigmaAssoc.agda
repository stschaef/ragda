{-# OPTIONS --cubical #-}
-- 1lab 1Lab.Type.Sigma's Σ-assoc, standalone: the family's body is headed by
-- the context variable C (antiUnify's Var arm, typeOfBV in the current
-- context) under level and type polymorphism.
module AccAntiUnifySigmaAssoc where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import AUPrelude

Σ-assoc : ∀ {ℓ ℓ' ℓ''} {A : Set ℓ} {B : A → Set ℓ'} {C : (x : A) → B x → Set ℓ''}
        → (Σ A λ x → Σ (B x) λ y → C x y) ≃ (Σ (Σ A B) λ x → C (x .fst) (x .snd))
Σ-assoc .fst (x , y , z) = (x , y) , z
Σ-assoc .snd .is-eqv ((x , y), z) = contr (fib .fst) (fib .snd)
  where fib = strict-fibres _ ((x , y) , z)
