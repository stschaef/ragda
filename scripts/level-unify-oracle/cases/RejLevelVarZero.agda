module RejLevelVarZero where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

h : (a : Level) → LEq a lzero → a ≡ lsuc lzero
h .lzero refl = refl
