module AccPLWith where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record P (A : Set) : Set where
  constructor mk
  field the : A
open P

-- A function with a `with`: the with-function `g-aux A p w` would itself be
-- projection-like if it were checked on its own; the call in `g`'s body is
-- built with every argument, so it must not be.
g : (A : Set) → P A → A
g A p with the p
... | a = a

t1 : g Bool (mk true) ≡ true
t1 = refl

t2 : (p : P Nat) → g Nat p ≡ the p
t2 p = refl

-- A where-function used from the right-hand side.
h : (A : Set) → P A → A
h A p = k A p
  where
  k : (B : Set) → P B → B
  k B q = the q

t3 : h Bool (mk false) ≡ false
t3 = refl
