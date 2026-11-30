module RejWokenPatLamLoops where

data Q : Set where
  a : Q

data O : Set where
  a : O

apply : {T : Set} → (T → T) → T → T
apply f x = f x

-- The woken lambda joins g's block and is termination-checked with it.
g : Q → Q
g q = apply (λ { a → g a }) q
