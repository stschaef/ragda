module AccLevelVarVar where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

-- `a ≟ b : Level`: basicUnifyStrategy solves one variable (eqUnLevel).
f : (a b : Level) → LEq a b → LEq b a
f a b refl = refl
