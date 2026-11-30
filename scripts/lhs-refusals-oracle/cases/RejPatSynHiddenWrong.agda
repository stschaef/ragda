module RejPatSynHiddenWrong where

-- If the hidden parameter were matched against the visible argument, getN
-- would return 4.

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data D : Set where
  c : {n : Nat} → Nat → D

pattern q {n} y = c {n} y

getN : D → Nat
getN (q {n} y) = n

t : getN (c {3} 4) ≡ 4
t = refl
