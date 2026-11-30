{-# OPTIONS --no-occurrence-analysis #-}
module AccOffData where

open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Data and record types are still analysed: only functions are not.
data Rose (A : Set) : Set where
  node : A → List (Rose A) → Rose A

record Stream′ (A : Set) : Set where
  inductive
  field
    hd : A
    tl : List (Stream′ A)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

size : {A : Set} → Rose A → Nat
sizes : {A : Set} → List (Rose A) → Nat
size (node _ rs) = suc (sizes rs)
sizes []       = 0
sizes (r ∷ rs) = size r + sizes rs

_ : size (node 1 (node 2 [] ∷ node 3 [] ∷ [])) ≡ 3
_ = refl

_ : map suc (1 ∷ 2 ∷ []) ≡ 2 ∷ 3 ∷ []
_ = refl
