-- `function`'s `instantiateFull` of the call arguments
-- (`Termination/TermCheck.hs:918`).  The underscore in `f _ (d n)` is solved
-- to `n` by the second argument's type; instantiated, the first column is
-- `n < suc n`.  Left standing, the solved meta was a `MetaV` to the
-- comparison, which this port answers `Unknown` and records as an
-- incompleteness (exit 86).
--
-- The second function is `~/agda/test/Succeed/Issue1075`'s `pfΓ` shape:
-- passing `p : P n` where `P n` unfolds to a hidden `Pi` inserts
-- `λ {m} → p {_m}` with `_m := m`, which is the eta redex `λ {m} → p {m}`
-- only once instantiated.
module AccSolvedMetaArgument where

open import Agda.Builtin.Nat

data D : Nat → Set where
  d : (n : Nat) → D n

f : (n : Nat) → D n → Nat
f zero    x = 0
f (suc n) x = f _ (d n)

data V : Nat → Set where
  v : ∀ {k} → V k

P : Nat → Set
P n = ∀ {m : Nat} → V m → Nat

g : (n : Nat) → P n → Nat
g zero    p = 0
g (suc n) p = g n p
