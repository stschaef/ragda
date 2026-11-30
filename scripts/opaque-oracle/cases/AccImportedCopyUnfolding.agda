-- `unfolding` a copy made in an imported module: upstream's copy table
-- (stCopiedNames) is this module's alone, and the name is found through the
-- imported module's addBackcopy entry (TypeChecking/Opacity.hs:142).
module AccImportedCopyUnfolding where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import OX.B
opaque
  unfolding C.b
  t : C.b ≡ true
  t = refl
