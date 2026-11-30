-- AccInstantiateFullCallArg's must-fail twin: `g` rebuilds `node k`, so
-- `f (node k) = g k = f (node k)` loops and agda rejects it.  The
-- instantiated argument `k` decreases into `g`; the way back does not.
module RejInstantiateFullCallArg where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  P  : Nat → Set

data W : Set where
  leaf : W
  node : (∀ {n} → P n → W) → W

Wf : Set
Wf = ∀ {n} → P n → W

f : W → Nat
g : Wf → Nat
f leaf     = zero
f (node k) = g k
g k = f (node k)
