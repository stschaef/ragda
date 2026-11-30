module RejRenamedUnobserved where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

h : N₁.Hombre → Nat
h x = x

-- A reflected pi with a "_" binder over Nat, which was respelled above: the
-- binder is named by pickName, and nothing below reads the name.
macro
  natToNat : Term → TC ⊤
  natToNat hole =
    unify hole (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) [])))

T : Set
T = natToNat

f : T
f x = suc x

_ : f 1 ≡ 1
_ = refl
