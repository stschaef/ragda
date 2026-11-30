-- An unquoteDecl in an opaque block: tcDefineFun puts `f` in the current
-- opaque block (issue #6959), so it does not unfold outside the block.
module RejUnqOpaqueOutside where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

_>>_ : TC ⊤ → TC ⊤ → TC ⊤
a >> b = bindTC a λ _ → b

opaque
  unquoteDecl f =
    declareDef (arg (arg-info visible (modality relevant quantity-ω)) f) (quoteTerm Nat) >>
    defineFun f (clause [] [] (lit (nat 0)) ∷ [])

test : f ≡ 0
test = refl
