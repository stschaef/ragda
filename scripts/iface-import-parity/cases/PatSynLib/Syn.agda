module Syn where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public
open import Agda.Builtin.List public

-- Simple, and one defined through another.
pattern two = suc (suc zero)
pattern three = suc two

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- A hidden parameter, and synonyms built from synonyms.
pattern cons {n} x xs = _∷_ {n} x xs
pattern [_] x = x ∷ []
pattern pair x y = x ∷ [ y ]

record Wrap : Set where
  constructor wrap
  field unwrap : Nat
open Wrap public

-- A record pattern and a literal pattern.
pattern wrapped n = record { unwrap = n }
pattern five = 5

-- Overloaded: one synonym name for two types, in two modules.
module OnList where
  pattern single x = x ∷ []
module OnVec where
  pattern single x = x ∷ []

-- An operator-shaped synonym with a fixity.
infixr 5 _:>_
pattern _:>_ x xs = x ∷ xs

pred2 : Nat → Nat
pred2 two = 0
pred2 (suc (suc n)) = n
pred2 n = n
