module RejEtaNoEtaDirective where
open import Agda.Builtin.Equality

record ⊤ : Set where
  no-eta-equality

test : (x y : ⊤) → x ≡ y
test x y = refl
