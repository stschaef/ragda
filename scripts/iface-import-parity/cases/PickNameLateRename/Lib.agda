module Lib where
open import Agda.Builtin.Nat public
open import Agda.Builtin.Unit public
open import Agda.Builtin.List public
open import Agda.Builtin.String public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Reflection public

infixl 1 _>>=_
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- `Nat → Nat` as a reflected pi with a "_" binder: unquoting it runs
-- pickName on the domain, whose head is Nat.
macro
  natToNat : Term → TC ⊤
  natToNat hole =
    unify hole (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) [])))
