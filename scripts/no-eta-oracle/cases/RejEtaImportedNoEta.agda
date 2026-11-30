module RejEtaImportedNoEta where
open import Agda.Builtin.Equality

open import Helper.NoEtaUnit

test : (x y : ⊤) → x ≡ y
test x y = refl
