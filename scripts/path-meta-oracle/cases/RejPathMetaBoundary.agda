{-# OPTIONS --cubical #-}
-- The path meta is declared a loop at `a`; its applications force it to be
-- `p`, which ends at `b`.  Only the boundary check sees the clash.
module RejPathMetaBoundary where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

postulate
  A : Set
  a b : A
  p : a ≡ b
  P : A → Set
  u : (i : I) → P (p i)

f : {q : a ≡ a} → ((i : I) → P (q i)) → A
f _ = a

test : A
test = f u
