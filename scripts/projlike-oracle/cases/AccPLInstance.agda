module AccPLInstance where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P (A : Set) : Set where
  constructor mk
  field the : A
open P

record Has (A : Set) : Set where
  constructor has
  field val : A

-- A projection-like function declared as an instance (Issue558c's shape):
-- the candidate term is projDropParsApply's `λ A → λ p → pick p`.
instance
  pick : {A : Set} → {{p : P A}} → Has A
  pick {{p}} = has (the p)

instance
  pb : P Bool
  pb = mk true

find : {A : Set} {{h : Has A}} → A
find {{h}} = Has.val h

t1 : find {Bool} ≡ true
t1 = refl
