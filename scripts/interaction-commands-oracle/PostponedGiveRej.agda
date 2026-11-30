-- As PostponedGiveAcc, but the given type makes the postponed pattern
-- lambda ill-typed once it is resumed: agda's give fails, so ragda must not
-- answer the give (an error, or a refusal).
-- Must-fail: a give that does not resume the postponed problem it unblocks
-- answers the give.
module PostponedGiveRej where

record ⊤ : Set where
  constructor tt

data Either (A B : Set) : Set where
  inl : A → Either A B
  inr : B → Either A B

U : Set → Set
U _ = {!!}

g : (X : Set) → Either X (U X) → U X
g X = λ { (inl _) → tt ; (inr tt) → tt }
