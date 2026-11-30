module AccQuoteDefsByNameId where
open import Agda.Primitive
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Equality

-- Declared in this order, so upstream`s NameId counters say q < p.
postulate
  q p : Level

vArg : Term → Arg Term
vArg = arg (arg-info visible (modality relevant quantity-ω))

lmax : Term → Term → Term
lmax x y = def (quote _⊔_) (vArg x ∷ vArg y ∷ [])

-- levelMax sorts summands by Ord Term: two Defs of one module by NameId,
-- i.e. declaration order, whatever order they were written in.
t : quoteTerm (Set (p ⊔ q)) ≡ agda-sort (set (lmax (def (quote q) []) (def (quote p) [])))
t = refl
