module RejNamedLambdaFakeProof where

data ⊥ : Set where
record ⊤ : Set where

proj2 : Set → {A B : Set} → Set
proj2 = λ _ {B = B} → B

inconsistent : proj2 ⊤ {⊤} {⊥}
inconsistent = _
