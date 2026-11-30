-- ragda-error: NotStrictlyPositive
-- A record type copy inside a mutual block; D is negative through it.
module RejCopyRecordNegDirect where

data ⊥ : Set where

module M (A : Set) where
  record Neg (X : Set) : Set where
    constructor mk
    field un : X → A

mutual
  module N = M ⊥

  data D : Set where
    lam : N.Neg D → D

app : D → D → ⊥
app (lam f) d = N.Neg.un f d

Omega : ⊥
Omega = app (lam (N.mk λ d → app d d)) (lam (N.mk λ d → app d d))
