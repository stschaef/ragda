module RejWildParam where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- (_ : Nat) (h : Nat) → Nat, with the first (visible) binder named by
-- pickName.  The clause's wildcards take the telescope's names, and the
-- record's projection takes them as hidden parameters.
macro
  ty : Term → TC ⊤
  ty hole =
    unify hole (pi (vArg (def (quote N₁.Hombre) [])) (abs "_"
               (pi (vArg (def (quote Nat) [])) (abs "h"
               (def (quote Nat) [])))))

T : Set
T = ty

g : T
g _ _ = zero
  module M where
    record R : Set where
      field fld : Nat

test : M.R 2 1 → Nat
test r = M.R.fld {h = 1} r
