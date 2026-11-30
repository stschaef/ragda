module AccPruneTypeMetaNamedImplicits where
open import Agda.Primitive

private
  variable
    ℓ : Level
    A : Set ℓ

id' : (A → A) → _
id' {ℓ} {A} f = f
