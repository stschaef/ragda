-- `compile`'s leaf (`CompiledClause/Compile.hs`, the `Nothing` arm of
-- `nextSplit`): "If there are more than one clauses, take the first one",
-- and an absurd first clause makes the leaf `Fail`.  Here the `false` branch
-- of `g`'s case tree holds the absurd clause first and the catch-all second,
-- so `g false t` is stuck: `refl` cannot prove `g false t ≡ 0` and `agda`
-- rejects the file.
--
-- Must-fail: take the first clause *with a body* at a leaf (what this port
-- did) and `g false t` reduces to `0` through the catch-all: WRONG-ACCEPT.
module RejAbsurdLeafFirst where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data ⊥ : Set where
record ⊤ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

g : (b : Bool) → T b → Nat
g false ()
g false y = 0
g true  y = 1

test : (t : T false) → g false t ≡ 0
test t = refl
