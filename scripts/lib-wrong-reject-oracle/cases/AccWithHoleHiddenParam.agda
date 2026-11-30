-- abstractTerm's `abstr` builds `hole Γ` with Γ's ArgInfo (getContextArgs,
-- Abstract.hs:184).  With default (visible) arguments the occurrence came
-- out ill-typed under the hidden module parameters {a} {A}, checkInternal
-- failed, and the rewrite abstracted nothing (stdlib
-- Data.List.NonEmpty.Properties length-++⁺, [UnequalTerms]).
module AccWithHoleHiddenParam where

open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality

foldr : ∀ {a b} {A : Set a} {B : Set b} → (A → B → B) → B → List A → B
foldr c n []       = n
foldr c n (x ∷ xs) = c x (foldr c n xs)

const : ∀ {a b} {A : Set a} {B : Set b} → A → B → A
const x _ = x

len : ∀ {a} {A : Set a} → List A → Nat
len = foldr (const suc) 0

record List⁺ {a} (A : Set a) : Set a where
  constructor _∷_
  field
    head : A
    tail : List A
open List⁺

module _ {a} {A : Set a} where
  _∷⁺_ : A → List⁺ A → List⁺ A
  x ∷⁺ (y ∷ xs) = x ∷ (y ∷ xs)

  length : List⁺ A → Nat
  length (x ∷ xs) = suc (len xs)

  _++⁺_ : List A → List⁺ A → List⁺ A
  xs ++⁺ ys = foldr _∷⁺_ ys xs

  length-++⁺ : (xs : List A) (ys : List⁺ A) →
               length (xs ++⁺ ys) ≡ len xs + length ys
  length-++⁺ [] ys = refl
  length-++⁺ (x ∷ xs) ys rewrite length-++⁺ xs ys = refl
