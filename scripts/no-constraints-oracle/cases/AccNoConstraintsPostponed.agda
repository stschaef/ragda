-- AccNoConstraintsSolved run inside a postponed type-checking problem.  `h`
-- has a meta type when `h five-or-six` is checked, so the application waits
-- (postponeArgs) until `suc` solves it, and the constraint solver resumes it
-- (the `UnBlock` constraint).  enterClosure puts back the environment of the
-- postponement, envSolvingConstraints = False included, so inside the macro
-- `?n := 1` wakes *and solves* `g ?n = 0` at once: nothing is left when
-- `noConstraints` looks, and the hole is 6.  Resumed still "solving
-- constraints", the woken constraint would sit in the queue, `noConstraints`
-- would fail, and the handler would answer 5.
module AccNoConstraintsPostponed where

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

app : {T : Set} → (T → Nat) → T → Nat
app f t = f t

x : Nat
x = app (λ h → h five-or-six) suc

test : x ≡ 7
test = refl
