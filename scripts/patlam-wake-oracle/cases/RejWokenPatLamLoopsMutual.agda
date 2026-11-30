module RejWokenPatLamLoopsMutual where

data Q : Set where
  a : Q

data O : Set where
  a : O

apply : {T : Set} → (T → T) → T → T
apply f x = f x

mutual
  g : Q → Q
  g q = apply (λ { a → k a }) q

  k : Q → Q
  k q = g q
