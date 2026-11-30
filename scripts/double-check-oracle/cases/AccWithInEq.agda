{-# OPTIONS --double-check #-}
module AccWithInEq where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.List

data Bool : Set where true false : Bool

even : Nat → Bool
even zero          = true
even (suc zero)    = false
even (suc (suc n)) = even n

filter : (Nat → Bool) → List Nat → List Nat
filter p []       = []
filter p (x ∷ xs) with p x
... | true  = x ∷ filter p xs
... | false = filter p xs

filter-idem : ∀ p xs → filter p (filter p xs) ≡ filter p xs
filter-idem p []       = refl
filter-idem p (x ∷ xs) with p x in eq
... | false = filter-idem p xs
... | true rewrite eq | filter-idem p xs = refl

_ : filter even (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 2 ∷ 4 ∷ []
_ = refl
