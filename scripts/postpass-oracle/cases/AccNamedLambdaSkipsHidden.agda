module AccNamedLambdaSkipsHidden where

data ⊥ : Set where
record ⊤ : Set where

proj2 : Set → {A B : Set} → Set
proj2 = λ _ {B = B} → B

consistent : proj2 ⊤ {⊥} {⊤}
consistent = _

computes : proj2 ⊤ {⊥} {⊤}
computes = record {}
