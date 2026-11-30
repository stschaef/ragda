-- `noConstraints` with nothing to catch its failure: the constraint
-- `g ?n = 0` it leaves is the error itself (UnsolvedConstraints), and the
-- declaration is rejected.
module RejNoConstraintsLeft where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Reflection

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
m >> k = bindTC m (λ _ → k)

varg : Term → Arg Term
varg = arg (arg-info visible (modality relevant quantity-ω))

g : Nat → Nat
g zero    = 0
g (suc _) = 0

macro
  six : Term → TC ⊤
  six hole = do
    n ← checkType unknown (def (quote Nat) [])
    noConstraints (unify (def (quote g) (varg n ∷ [])) (lit (nat 0)))
    unify n (lit (nat 1))
    unify hole (lit (nat 6))

x : Nat
x = six
