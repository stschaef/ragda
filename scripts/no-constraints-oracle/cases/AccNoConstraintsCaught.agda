-- `noConstraints m` (tcNoConstraints, Unquote.hs:777) is reallyNoConstraints:
-- a constraint `m` leaves behind is the error UnsolvedConstraints, which
-- `catchTC` catches.  Here `g ?n = 0` is left (it is blocked on `?n`), so
-- the handler runs and the hole is 5; the rest of the first branch, which
-- would solve `?n` and make the hole 6, never runs.
module AccNoConstraintsCaught where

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
        noConstraints (unify (def (quote g) (varg n ∷ [])) (lit (nat 0)))
        unify n (lit (nat 1))
        unify hole (lit (nat 6)))
    (unify hole (lit (nat 5)))

x : Nat
x = five-or-six

test : x ≡ 5
test = refl
