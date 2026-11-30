module RejLevelSucSuc where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

-- `lsuc a ≟ lsuc b`: not a variable after eqUnLevel, and Level is not
-- data, so the unifier is stuck (Fail/LevelUnification).
g : (a b : Level) → LEq (lsuc a) (lsuc b) → LEq a b
g a b refl = refl
