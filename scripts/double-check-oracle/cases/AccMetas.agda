{-# OPTIONS --double-check #-}
module AccMetas where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.List

-- Solutions of several shapes: a level, a type, a function, a record.
id : ∀ {a} {A : Set a} → A → A
id x = x

_∘_ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

pairs : List (Σ Nat λ n → n ≡ n)
pairs = map (λ n → n , refl) (1 ∷ 2 ∷ [])

three : Σ Nat λ n → n ≡ 3
three = _ , refl

lemma : map (id ∘ suc) (1 ∷ 2 ∷ []) ≡ 2 ∷ 3 ∷ []
lemma = refl

swap : ∀ {a b} {A : Set a} {B : Set b} → Σ A (λ _ → B) → Σ B (λ _ → A)
swap p = snd p , fst p

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)
