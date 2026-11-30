module AccLevelVarDot where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

f : (a b : Level) → LEq a b → LEq b a
f a .a refl = refl
