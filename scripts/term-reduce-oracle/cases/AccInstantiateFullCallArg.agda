-- `function`'s `instantiateFull` on the call's arguments
-- (Termination/TermCheck.hs:925).  `g k` is checked at `Wf`, which reduces
-- to an implicit Pi, so the argument is elaborated to `λ {n} → k {_n}` with
-- `_n := n`.  Only once that nested meta is instantiated does the argument
-- eta-contract to `k`, a subterm of `node k` (Succeed/Issue1075's `pfΓ`).
module AccInstantiateFullCallArg where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

postulate
  P  : Nat → Set
  p0 : P zero

data W : Set where
  leaf : W
  node : (∀ {n} → P n → W) → W

Wf : Set
Wf = ∀ {n} → P n → W

f : W → Nat
g : Wf → Nat
f leaf     = zero
f (node k) = g k
g k = f (k p0)
