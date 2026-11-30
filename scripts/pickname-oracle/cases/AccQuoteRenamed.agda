module AccQuoteRenamed where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Nat
import Agda.Builtin.Nat as N₁ renaming (Nat to Hombre)

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- The binder name pickName gives `quote N₁.Hombre`, read back through
-- checkType.
macro
  pk : Term → TC ⊤
  pk hole = do
    t ← checkType (pi (vArg (def (quote N₁.Hombre) [])) (abs "_" (def (quote Nat) [])))
                  (agda-sort (lit 0))
    picked t
    where
    picked : Term → TC ⊤
    picked (pi _ (abs x _)) = unify hole (lit (string x))
    picked _ = unify hole (lit (string "(no binder)"))

_ : pk ≡ "h"
_ = refl
