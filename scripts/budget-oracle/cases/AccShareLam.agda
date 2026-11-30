module AccShareLam where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- A function value that captures an unevaluated argument and is applied
-- many times: the argument is evaluated once (call by need), not once per
-- application (2000 x 100000 steps: the step budget, exit 86).
big : Nat → Nat
big zero = 0
big (suc n) = big n

g : Nat → Nat → Nat
g e = λ y → e + y

app : (Nat → Nat) → Nat → Nat
app f zero = 0
app f (suc k) = f (app f k)

test : app (g (big 100000)) 2000 ≡ 0
test = refl

-- The captured argument mentions a variable bound inside the term, with the
-- index the ambient `x` has outside.
test′ : (x : Nat) → (λ (y : Nat) → app (g (y + x)) 3)
                  ≡ (λ y → (y + x) + ((y + x) + ((y + x) + 0)))
test′ x = refl
