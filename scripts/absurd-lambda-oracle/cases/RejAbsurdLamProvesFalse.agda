module RejAbsurdLamProvesFalse where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data ⊥ : Set where

-- `λ ()` at a non-empty domain must be refused, or this proves
-- true ≡ false via the T trick.
T : Bool → Set
T true  = Nat
T false = ⊥

f : Bool → ⊥
f = λ ()

bad : ⊥
bad = f true
