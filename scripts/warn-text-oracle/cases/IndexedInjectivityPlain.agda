{-# OPTIONS --without-K #-}
module IndexedInjectivityPlain where

-- The twin of IndexedInjectivity: without --cubical-compatible no left
-- inverse is asked for, and nothing is printed.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc  : {n : Nat} (i : Fin n) → Fin (suc n)

pred-injective : ∀ {o} {m n : Fin o} → Fin.suc m ≡ suc n → m ≡ n
pred-injective refl = refl

down : ∀ {n} → Fin (suc (suc n)) → Fin (suc n)
down zero    = zero
down (suc i) = i
