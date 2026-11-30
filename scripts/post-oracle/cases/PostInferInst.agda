module PostInferInst where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Equality public

record C (n : Nat) : Set where
  field
    k : Nat
    p : k ≡ n

record P (n : Nat) : Set where
  field
    v : Nat
    ⦃ i ⦄ : C n

-- The missing clause for the instance field is inferred by the coverage
-- checker (Coverage.hs inferMissingClause), by instance search under the
-- module parameter n, in the telescope (n m).
module M (n : Nat) where
  instance
    iC : C n
    iC = record { k = n ; p = refl }

  f : Nat → P n
  P.v (f m) = m

  -- The same in a where-module, whose parameters are n and m
  -- (Succeed/Issue2911's shape).
  g : Nat → Nat
  g m = C.k (P.i h)
    where
      h : P n
      P.v h = m

open M public
