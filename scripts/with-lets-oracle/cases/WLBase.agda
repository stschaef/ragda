module WLBase where

-- Shared helper of the with-lets-oracle rows (not a row itself).
open import Agda.Builtin.Nat public
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Sigma public

infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
