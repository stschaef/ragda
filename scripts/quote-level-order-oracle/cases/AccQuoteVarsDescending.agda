module AccQuoteVarsDescending where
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

-- Vars sort by descending de Bruijn index (#2765).
f : (a b : Level) → Set
f a b = quoteTerm (Set (a ⊔ b)) ≡ agda-sort (set (lmax (var 1 []) (var 0 [])))

t : (a b : Level) → f a b
t a b = refl
