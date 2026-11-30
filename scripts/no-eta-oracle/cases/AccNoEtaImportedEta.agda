{-# OPTIONS --no-eta-equality #-}
module AccNoEtaImportedEta where
open import Agda.Builtin.Equality

open import Helper.EtaUnit

test : (x y : ⊤) → x ≡ y
test x y = refl
