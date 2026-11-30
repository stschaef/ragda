module RejShareLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- As AccShareLam's second test with the bound and the ambient variable
-- exchanged in the captured argument, and its first with another value.
big : Nat → Nat
big zero = 0
big (suc n) = big n

g : Nat → Nat → Nat
g e = λ y → e + y

app : (Nat → Nat) → Nat → Nat
app f zero = 0
app f (suc k) = f (app f k)

test′ : (x : Nat) → (λ (y : Nat) → app (g (y + x)) 3)
                  ≡ (λ y → (x + y) + ((x + y) + ((x + y) + 0)))
test′ x = refl
