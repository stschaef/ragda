-- A pattern lambda postponed on a hole (catchIlltypedPatternBlockedOnMeta):
-- the load lists the alias meta and "Unsolved constraints"; giving the hole
-- wakes the postponed problem, which then checks (test/interaction/Issue2028).
-- Must-fail: a load that drops the postponed problem instead of keeping its
-- UnBlock answers the load differently.
module PostponedGiveAcc where

record ⊤ : Set where
  constructor tt

data Either (A B : Set) : Set where
  inl : A → Either A B
  inr : B → Either A B

U : Set → Set
U _ = {!!}

g : (X : Set) → Either X (U X) → U X
g X = λ { (inl _) → tt ; (inr tt) → tt }
