-- 1lab Data.Partial.Base: an unquoteDecl in the where block of an abstract
-- definition, used by that definition.
module AccUnqWhereAbstract where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

_>>_ : TC ⊤ → TC ⊤ → TC ⊤
a >> b = bindTC a λ _ → b

abstract
  g : Nat
  g = f
    where unquoteDecl f =
            declareDef (arg (arg-info visible (modality relevant quantity-ω)) f) (quoteTerm Nat) >>
            defineFun f (clause [] [] (lit (nat 3)) ∷ [])

  test : g ≡ 3
  test = refl
