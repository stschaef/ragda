-- AccNoConstraintsPostponed, claiming the handler ran (suc 5).
module RejNoConstraintsPostponed where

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

test : x ≡ 6
test = refl
