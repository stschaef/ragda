module AccLevelVarSuc where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

k : (a b : Level) → LEq a (lsuc b) → a ≡ lsuc b
k .(lsuc b) b refl = refl
