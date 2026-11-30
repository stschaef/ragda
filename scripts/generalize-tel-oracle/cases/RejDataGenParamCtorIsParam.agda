module RejDataGenParamCtorIsParam where

open import Agda.Primitive
open import Agda.Builtin.Equality

private
  variable
    ℓ : Level

-- The constructor's ℓ is the data type's generalised parameter, not a
-- fresh generalisation (bindGeneralizablesIfInserted).
data V {C : Set ℓ} (a : C) : Set ℓ where
  v : ℓ ≡ ℓ → V a

v' : {ℓ : Level} {C : Set ℓ} {a : C} → lzero ≡ lzero → V a
v' = v
