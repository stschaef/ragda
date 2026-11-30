module AccLevelVarMax where
open import Agda.Primitive
open import Agda.Builtin.Equality

data LEq : Level → Level → Set where
  refl : ∀ {l} → LEq l l

g : (a b c : Level) → LEq c (a ⊔ b) → c ≡ (b ⊔ a)
g a b .(a ⊔ b) refl = refl
