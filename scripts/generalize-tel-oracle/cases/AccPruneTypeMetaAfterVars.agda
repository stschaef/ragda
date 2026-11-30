module AccPruneTypeMetaAfterVars where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

id' : (A → A) → _
id' f = f

test : {ℓ : Level} {A : Set ℓ} → (A → A) → A → A
test = id'
