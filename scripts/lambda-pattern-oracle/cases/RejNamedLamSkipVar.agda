-- A named hidden binder `{y = y}` skips the hidden `{x : P a}` before it
-- (`splitImplicitBinderT`, Rules/Term.hs).  The skipped binder occupies a
-- de Bruijn slot; when ragda added it to the context without its variable
-- stack entry, the body's `w` resolved one slot off, to `x : P a`, and this
-- ill-typed definition (`w : Q`, not `P a`) was ACCEPTED.
module RejNamedLamSkipVar where

postulate
  A Q : Set
  P : A → Set

k : (a : A) → ({x : P a} {y : Q} → P a) → Set
k _ _ = Q

f : (a : A) → Q → Set
f a w = k a (λ {y = y} → w)
