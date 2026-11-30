module AccInferTacticField where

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

-- The missing `.y` clause is inferred by running the tactic, whose `x` is
-- the *defined* value's field (splitResultRecord's fieldSub).
t : List Bool → Class
t []      .x = false
t (b ∷ _) .x = b

test : (b : Bool) → t (b ∷ []) .y ≡ b
test b = refl
