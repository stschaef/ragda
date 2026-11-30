{-# OPTIONS --syntactic-equality #-}
module AccSyntacticEqualityUnlimited where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

_++_ : ∀ {A m n} → Vec A m → Vec A n → Vec A (m + n)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

+-assoc : ∀ m n o → (m + n) + o ≡ m + (n + o)
+-assoc zero    n o = refl
+-assoc (suc m) n o = cong suc (+-assoc m n o)

id : {A : Set} → A → A
id x = x

t : (xs : Vec Nat 3) → id (xs ++ xs) ≡ (xs ++ xs)
t xs = refl

u : (f : Nat → Nat) (n : Nat) → f (n + 0) ≡ f (n + 0)
u f n = refl

