{-# OPTIONS --cubical-compatible #-}
module IndexedQualified where

-- The constructor is printed as the scope spells it: `suc` is not in scope
-- unqualified here.  One function is in a parameterised module, one in a
-- `where` block.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality

module N = Agda.Builtin.Nat

data Vec (A : Set) : Nat → Set where
  []  : Vec A N.zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (N.suc n)

module M (A : Set) where
  tail : ∀ {n} → Vec A (N.suc n) → Vec A n
  tail (x ∷ xs) = xs

  head : ∀ {n} → Vec A (N.suc n) → A
  head (x ∷ xs) = x
    where
    unused : ∀ {n} → Vec A (N.suc n) → A
    unused (y ∷ ys) = y
