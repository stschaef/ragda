-- ragda-error: NotStrictlyPositive
-- A data type copy inside a mutual block; D is negative through it directly
-- (the copy reduces while the constructor telescope is normalised).
module RejCopyDataNegDirect where

data ⊥ : Set where

module M (A : Set) where
  data Neg (X : Set) : Set where
    neg : (X → A) → Neg X

mutual
  module N = M ⊥

  data D : Set where
    lam : N.Neg D → D

app : D → D → ⊥
app (lam (N.neg f)) = f

Omega : ⊥
Omega = app (lam (N.neg λ d → app d d)) (lam (N.neg λ d → app d d))
