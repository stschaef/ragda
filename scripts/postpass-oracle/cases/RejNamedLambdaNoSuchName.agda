module RejNamedLambdaNoSuchName where

f : Set → {A B : Set} → Set
f = λ _ {C = B} {A} → A
