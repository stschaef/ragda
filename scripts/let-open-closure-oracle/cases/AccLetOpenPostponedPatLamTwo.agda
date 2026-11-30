module AccLetOpenPostponedPatLamTwo where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

record R : Set where
  field
    x : Nat

app : {A B : Set} → (A → B) → A → B
app f a = f a

-- AccLetOpenPostponedPatLam with two records in context: the copy's
-- parameter is `s` (the one opened), not `r`.
f : R → R → Nat
f r s = app (let open R s in λ { (a , b) → x + a + b }) (1 , 2)

_ : f record { x = 10 } record { x = 20 } ≡ 23
_ = refl
