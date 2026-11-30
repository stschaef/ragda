{-# OPTIONS --cubical-compatible #-}
module IndexedInjectivity where

-- UnsupportedIndexedMatch (Coverage.hs:1084): the unifier solved the index
-- equation `suc n = suc m` by injectivity, which has no left inverse.  The
-- range is the definition's clauses, the frame the definition.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc  : {n : Nat} (i : Fin n) → Fin (suc n)

pred-injective : ∀ {o} {m n : Fin o} → Fin.suc m ≡ suc n → m ≡ n
pred-injective refl = refl

-- Two clauses, one definition: one warning at the range of both.
down : ∀ {n} → Fin (suc (suc n)) → Fin (suc n)
down zero    = zero
down (suc i) = i
