module RejShareLamValue where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- As AccShareLam's first test, stating another value.
big : Nat → Nat
big zero = 0
big (suc n) = big n

g : Nat → Nat → Nat
g e = λ y → e + y

app : (Nat → Nat) → Nat → Nat
app f zero = 0
app f (suc k) = f (app f k)

test : app (g (big 100000)) 2000 ≡ 1
test = refl
