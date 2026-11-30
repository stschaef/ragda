module RejPruneTypeMetaWrongSort where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

id' : (A → A) → _
id' f = f

test : {ℓ : Level} {A : Set ℓ} → (A → A) → Set ℓ
test = id'
