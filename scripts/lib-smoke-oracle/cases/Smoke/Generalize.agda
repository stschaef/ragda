-- Helper (not a row): generalised variables: levels, types depending on
-- generalised levels, indices, generalisation in data and record
-- telescopes, and instance arguments over generalised types.
module Smoke.Generalize where

open import Smoke.Base

variable
  a b c : Level
  A : Set a
  B : Set b
  C : Set c
  m n k : ℕ

infixr 5 _∷_
data Vec (A : Set a) : ℕ → Set a where
  []  : Vec A zero
  _∷_ : A → Vec A n → Vec A (1+ n)

variable
  xs ys : Vec A n

infixr 5 _++_
_++_ : Vec A m → Vec A n → Vec A (m +ℕ n)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

replicate : A → Vec A n
replicate {n = zero} x = []
replicate {n = 1+ n} x = x ∷ replicate x

-- The generalised index of `xs` is bound before `xs` itself.
map-id : map (λ x → x) xs ≡ xs
map-id {xs = []}     = refl
map-id {xs = x ∷ xs} = cong (x ∷_) map-id

map-++ : (f : A → B) (xs : Vec A m) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       = refl
map-++ f (x ∷ xs) = cong (f x ∷_) (map-++ f xs)

-- Generalisation in a data telescope and in a record telescope.
data All {A : Set a} (P : A → Set b) : ∀ {n} → Vec A n → Set (a ⊔ b) where
  []  : All P []
  _∷_ : ∀ {x} → P x → All P xs → All P (x ∷ xs)

record Sized (xs : Vec A n) : Set where
  field
    size    : ℕ
    size-ok : size ≡ n

sized : (xs : Vec A n) → Sized xs
sized {n = n} xs = record { size = n ; size-ok = refl }

-- Named generalised arguments given explicitly, in either order.
three′ : Vec ℕ 3
three′ = replicate {A = ℕ} {n = 3} 7

all-three : All (λ x → x ≡ 7) three′
all-three = refl ∷ refl ∷ refl ∷ []
