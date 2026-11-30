-- The twin of AccNoConstraintsCaught: the computation under `noConstraints`
-- solves the constraint it adds (`g ?n = 0`, then `?n := 1` wakes it), so
-- nothing is left, `noConstraints` succeeds, and the hole is 6.
module AccNoConstraintsSolved where

open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Equality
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
  five-or-six : Term → TC ⊤
  five-or-six hole = catchTC
    (do n ← checkType unknown (def (quote Nat) [])
        noConstraints
          (do unify (def (quote g) (varg n ∷ [])) (lit (nat 0))
              unify n (lit (nat 1)))
        unify hole (lit (nat 6)))
    (unify hole (lit (nat 5)))

x : Nat
x = five-or-six

test : x ≡ 6
test = refl
