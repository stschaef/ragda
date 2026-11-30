module AccPatSynHidden where

-- A hidden synonym parameter: `q y` gets a wildcard for `{n}`, `q {n} y`
-- binds it.  The ≡-by-refl rows pin which argument is which.

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data D : Set where
  c : {n : Nat} → Nat → D

pattern q {n} y = c {n} y

getN : D → Nat
getN (q {n} y) = n

getY : D → Nat
getY (q y) = y

t1 : getN (c {3} 4) ≡ 3
t1 = refl

t2 : getY (c {3} 4) ≡ 4
t2 = refl

mk : D
mk = q {7} 8

t3 : getN mk ≡ 7
t3 = refl
