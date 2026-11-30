-- Twin of AccUnqAbstractInside: outside the abstract block the unquoted
-- `f` is abstract and does not unfold, so `refl` must fail.
module RejUnqAbstractOutside where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

_>>_ : TC ⊤ → TC ⊤ → TC ⊤
a >> b = bindTC a λ _ → b

abstract
  unquoteDecl f =
    declareDef (arg (arg-info visible (modality relevant quantity-ω)) f) (quoteTerm Nat) >>
    defineFun f (clause [] [] (lit (nat 0)) ∷ [])

test : f ≡ 0
test = refl
