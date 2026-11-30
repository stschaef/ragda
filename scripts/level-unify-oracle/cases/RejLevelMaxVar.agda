module RejLevelMaxVar where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

g : (a b : Level) → LEq (a ⊔ b) a → LEq a b
g a b refl = refl
