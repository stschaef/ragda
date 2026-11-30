module AccPruneTypeMetaApp where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

app : (A → A) → A → _
app f x = f x

test : {ℓ : Level} {A : Set ℓ} → (A → A) → A → A
test = app
