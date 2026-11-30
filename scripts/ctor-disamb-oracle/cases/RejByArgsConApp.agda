-- `AccBlockedByArgs` with the argument written as a constructor instead of
-- the named `n`.  `visibleVarArgs` only reads `A.Var`s and `A.Def`s, so the
-- skeleton is `[Nothing]`, both alternatives survive, upstream postpones for
-- ever, and `agda` 2.9.0 rejects.  "Try each alternative and keep the one
-- that typechecks" would accept it with `B.c`.
module RejByArgsConApp where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat

data A : Set where
  c : Bool → A

data B : Set where
  c : Nat → B

postulate
  P : {X : Set} → X → Set
  p : {X : Set} (x : X) → P x

bad : P (c zero)
bad = p _
