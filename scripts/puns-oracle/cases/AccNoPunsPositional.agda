module AccNoPunsPositional where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Without the option `{n}` binds the FIRST hidden argument.
f : {m n : Nat} → Nat
f {n} = n

test : f {1} {2} ≡ 1
test = refl
