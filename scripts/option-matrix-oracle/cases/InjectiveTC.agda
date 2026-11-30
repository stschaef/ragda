module InjectiveTC where

open import Agda.Builtin.Equality

data D : Set → Set where

inj : {A B : Set} → D A ≡ D B → A ≡ B
inj refl = refl
