module RejCheckFunDefIllTyped where
open import Agda.Builtin.Equality

data N : Set where
  z : N
  s : N → N

f : N → N
f n = g' n
  where
    g : _
    g k = z k
    g' : N → N
    g' = g

test : f z ≡ s z
test = refl
