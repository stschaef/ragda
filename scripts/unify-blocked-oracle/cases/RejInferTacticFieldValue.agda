module RejInferTacticFieldValue where

open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality

defaultTo : {A : Set} (x : A) → Term → TC ⊤
defaultTo x hole = bindTC (quoteTC x) (unify hole)

record Class : Set where
  field
    x : Bool
    @(tactic defaultTo x) {y} : Bool
open Class

t : List Bool → Class
t []      .x = false
t (b ∷ _) .x = b

-- The tactic's `x` is this clause's own field, not some other value.
test : t (true ∷ []) .y ≡ false
test = refl
