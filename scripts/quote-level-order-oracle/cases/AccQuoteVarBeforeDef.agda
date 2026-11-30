module AccQuoteVarBeforeDef where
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

f : (a : Level) → Set
f a = quoteTerm (Set (p ⊔ a)) ≡ agda-sort (set (lmax (var 0 []) (def (quote p) [])))

t : (a : Level) → f a
t a = refl
