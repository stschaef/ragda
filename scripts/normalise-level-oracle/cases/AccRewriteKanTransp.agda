{-# OPTIONS --cubical #-}
-- The goal mentions `transp (λ i → A) i0 y` as the Kan operation of `List`
-- built it, with the level line `λ i → Level (Max 0 [Plus 0 ℓ])`; the
-- `rewrite` equation mentions it as `transport reflp y` elaborated, with
-- `λ i → ℓ`.  `normalise` makes the two the same term (Reduce.hs:1390).
module AccRewriteKanTransp where

open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality renaming (_≡_ to _≡ᵢ_ ; refl to reflᵢ)

reflp : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
reflp {x = x} i = x

transport : ∀ {ℓ} {A B : Set ℓ} → A ≡ B → A → B
transport p = transp (λ i → p i) i0

data List {ℓ} (A : Set ℓ) : Set ℓ where
  []  : List A
  _∷_ : A → List A → List A

module _ {ℓ} (A : Set ℓ) (f : A → Bool)
         (lem : (y : A) → f (transport reflp y) ≡ᵢ true) where

  g : Bool → A → A → A
  g true  y z = y
  g false y z = z

  hd : A → List A → A
  hd d [] = d
  hd d (x ∷ _) = x

  h : A → A → A
  h y z = g (f (hd y (transport reflp (y ∷ [])))) y z

  test : (y z : A) → h y z ≡ᵢ y
  test y z rewrite lem y = reflᵢ
