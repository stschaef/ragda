module UsingBase where

-- Shared helper of the using-oracle rows (not a row itself).
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public

infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

pair : {A B : Set} → A → B → A × B
pair a b = a , b

data ⊥ : Set where
record ⊤ : Set where
  constructor tt

T : Bool → Set
T true  = ⊤
T false = ⊥

infixr 5 _∷_
data Vec (A : Set) : Nat → Set where
  []  : Vec A 0
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- A record without eta, one that may still be matched on, and a data type
-- with one constructor.
record NoEta : Set where
  no-eta-equality
  constructor mk
  field out : Nat

record NoEtaPat : Set where
  no-eta-equality
  pattern
  constructor mkp
  field outp : Nat

data Box : Set where
  box : Nat → Box
