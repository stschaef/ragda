module RejWithEtaModuleParam (A : Set) (a : A → A) where

test : Set
test with (λ (x : A) → a x)
... | _ = A
