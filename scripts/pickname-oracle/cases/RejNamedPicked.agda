module RejNamedPicked where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)

vArg hArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
hArg = arg (arg-info hidden (modality relevant quantity-ω))

postulate D : Nat → Nat → Set

-- {_ : Nat} {h : Nat} → D 1 0, with the first binder named by pickName.
macro
  ty : Term → TC ⊤
  ty hole =
    unify hole (pi (hArg (def (quote N₁.Hombre) [])) (abs "_"
               (pi (hArg (def (quote Nat) [])) (abs "h"
               (def (quote D) (vArg (var 1 []) ∷ vArg (var 0 []) ∷ []))))))

T : Set
T = ty

postulate g : T

test : D 2 1
test = g {h = 1}
