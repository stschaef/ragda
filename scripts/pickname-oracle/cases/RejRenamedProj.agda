module RejRenamedProj where
open import Agda.Builtin.Reflection renaming (bindTC to _>>=_)
open import Agda.Builtin.Equality
open import Agda.Builtin.String
open import Agda.Builtin.Nat

-- A renamed projection: agda says "c" (from Car), not "e" (from Elem):
-- the checker rebuilds the projection elimination from the projection's
-- own name, so the occurrence's spelling is lost.
record R : Set₁ where
  field Car : Set
open R renaming (Car to Elem)

macro
  m : Name → Term → TC _
  m f hole = do
     ty ← getType f
     ty ← normalise ty
     quoteTC ty >>= unify hole

infix 0 _∋_
_∋_ : (A : Set) → A → A
A ∋ x = x

binderName : Term → String
binderName (pi _ (abs _ (pi _ (abs x _)))) = x
binderName _                = "(no binder)"

f : (r : R) → Elem r → Nat
f r x = 0

g : (r : R) → R.Car r → Nat
g r x = 0

h : (r : R) → r .R.Car → Nat
h r x = 0

_ = binderName (m f) ≡ "e" ∋ refl
_ = binderName (m g) ≡ "c" ∋ refl
_ = binderName (m h) ≡ "c" ∋ refl
