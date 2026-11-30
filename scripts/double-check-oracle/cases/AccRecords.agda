{-# OPTIONS --double-check #-}
module AccRecords where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.List

record Monoid a : Set (lsuc a) where
  field
    Carrier : Set a
    ε       : Carrier
    _∙_     : Carrier → Carrier → Carrier
    idˡ     : ∀ x → ε ∙ x ≡ x

open Monoid

ℕ+ : Monoid lzero
ℕ+ .Carrier = Nat
ℕ+ .ε       = 0
ℕ+ ._∙_     = _+_
ℕ+ .idˡ _   = refl

prod : ∀ {a b} → Monoid a → Monoid b → Monoid (a ⊔ b)
prod M N = record
  { Carrier = Σ (Carrier M) λ _ → Carrier N
  ; ε       = ε M , ε N
  ; _∙_     = λ p q → (M ∙ fst p) (fst q) , (N ∙ snd p) (snd q)
  ; idˡ     = λ { (x , y) → lemma (idˡ M x) (idˡ N y) }
  }
  where
  lemma : ∀ {a b} {A : Set a} {B : Set b} {x x′ : A} {y y′ : B}
        → x ≡ x′ → y ≡ y′ → _≡_ {A = Σ A λ _ → B} (x , y) (x′ , y′)
  lemma refl refl = refl

_ : (prod ℕ+ ℕ+ ∙ (1 , 2)) (3 , 4) ≡ (4 , 6)
_ = refl
