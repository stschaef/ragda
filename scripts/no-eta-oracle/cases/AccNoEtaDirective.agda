{-# OPTIONS --no-eta-equality #-}
module AccNoEtaDirective where
open import Agda.Builtin.Equality

-- An explicit eta-equality directive wins over the option
-- (Rules/Record.hs:210, EtaFromDirective).
record ⊤ : Set where
  eta-equality

test : (x y : ⊤) → x ≡ y
test x y = refl
