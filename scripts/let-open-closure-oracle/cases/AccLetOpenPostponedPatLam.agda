module AccLetOpenPostponedPatLam where

open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality

record R : Set where
  field
    x : Nat

app : {A B : Set} → (A → B) → A → B
app f a = f a

-- `open R r` in a let copies R's fields abstracted over the context `r`
-- (withAnonymousModule, Rules/Term.hs:2108).  The pattern lambda cannot be
-- checked until `A` is known, so it is postponed and resumed in its stored
-- closure, whose environment must still say that the copy's parameter is `r`.
f : R → Nat
f r = app (let open R r in λ { (a , b) → x + a + b }) (1 , 2)

_ : f record { x = 10 } ≡ 13
_ = refl
