-- ragda-error: NotStrictlyPositive
-- AccEtaReducedArity with a negative target: the expanded arity must not
-- lose the occurrence.
module RejEtaReducedArityNeg where

data ⊥ : Set where

module M (A : Set) where
  data Neg (X : Set) : Set where
    neg : (X → A) → Neg X

mutual
  G : Set → Set
  G = M.Neg ⊥

  data D : Set where
    lam : G D → D
