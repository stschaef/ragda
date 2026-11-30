module RejLevelSucVarCycle where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

g : (a : Level) → LEq a (lsuc a) → LEq a lzero
g a refl = refl
