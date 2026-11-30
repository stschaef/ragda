module AccLvlSummandClosed where

open import Agda.Primitive

-- grammars Combinator.Grammars.Dyck: both sides carry the closed summand 2
-- beside a neutral atom that is equal only up to eta, so the comparison
-- reaches equalLevel's pointwise arm with the pair (2, 2).  Upstream compares
-- that pair as lsuc (lsuc lzero) against itself.
postulate
  F : (Level → Level) → Level
  g : Level → Level
  P : (l : Level) → Set l → Set
  A : Set (lsuc (lsuc lzero) ⊔ F g)

test : Set
test = P (lsuc (lsuc lzero) ⊔ F (λ x → g x)) A
