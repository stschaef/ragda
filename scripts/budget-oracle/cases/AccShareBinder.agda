module AccShareBinder where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

-- The sharing of AccShareEtaMatch must not confuse a variable bound inside
-- the term with the ambient variable of the same de Bruijn index: here the
-- comparison goes under `λ y`, where `y` has the index `x` has outside, and
-- the pairs taken apart mention both.
k : Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
k (a , b) = (a + a , b)

test : (x : Nat) → (λ (y : Nat) → fst (k (k (y , x))) + snd (k (k (x , y))))
                 ≡ (λ y → ((y + y) + (y + y)) + y)
test x = refl

-- The same pairs at the outer depth, in the same definition.
test′ : (x : Nat) → fst (k (k (x , x))) ≡ (x + x) + (x + x)
test′ x = refl

-- A function that returns the pair's components under its own binder.
under : Σ Nat (λ _ → Nat) → Nat → Nat
under (a , b) = λ y → (a + y) + b

test″ : (x : Nat) → (λ (y : Nat) → under (k (y , x)) y) ≡ (λ y → ((y + y) + y) + x)
test″ x = refl
