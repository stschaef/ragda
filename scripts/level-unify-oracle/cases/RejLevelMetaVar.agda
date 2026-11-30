module RejLevelMetaVar where
open import Agda.Primitive
open import Agda.Builtin.Equality

-- The hidden index `l` is solved by a meta at elaboration, so the
-- unifier sees it as a `Level` term (Max/Plus), not as a variable or `lsuc`.
data LEq : {l : Level} → Set l → Level → Setω where
  refl : ∀ {l} {A : Set l} → LEq A l

f : (a b : Level) (A : Set a) → LEq A b → b ≡ lsuc a
f a .a A refl = refl
