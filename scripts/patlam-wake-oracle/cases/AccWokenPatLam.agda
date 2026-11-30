module AccWokenPatLam where

data Q : Set where
  a : Q

data O : Set where
  a : O

apply : {T : Set} → (T → T) → T → T
apply f x = f x

g : Q → Q
g q = apply (λ { a → a }) q
