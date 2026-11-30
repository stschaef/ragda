module AccBlockedPatternPostponed where

-- A pattern-matching lambda whose domain is a meta when it is checked
-- (issues 480, 1159): the left-hand side is blocked, the lambda is postponed
-- (catchIlltypedPatternBlockedOnMeta), and checked once the argument has
-- solved the meta.  The ≡-by-refl rows pin what the lambda computes.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

app : {A B : Set} → (A → B) → A → B
app f x = f x

t1 : app (λ { true → false ; false → true }) true ≡ false
t1 = refl

t2 : app (λ { true → false ; false → true }) false ≡ true
t2 = refl

data Q : Set where
  a : Q

postulate
  helper : ∀ {T : Set} → (T → T) → T

t3 : Q
t3 = helper λ { a → a }
