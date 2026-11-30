module AccLevelMetaMax where
open import Agda.Primitive
open import Agda.Builtin.Equality

-- The hidden index `l` is solved by a meta at elaboration, so the
-- unifier sees it as a `Level` term (Max/Plus), not as a variable or `lsuc`.
data LEq : {l : Level} → Set l → Level → Setω where
  refl : ∀ {l} {A : Set l} → LEq A l

f : (a b c : Level) (A : Set (a ⊔ b)) → LEq A c → c ≡ (b ⊔ a)
f a b .(a ⊔ b) A refl = refl
