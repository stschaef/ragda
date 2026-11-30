module AccWithEtaLocal (A : Set) where

test : (A → A) → Set
test a with (λ (x : A) → a x)
... | _ = A
