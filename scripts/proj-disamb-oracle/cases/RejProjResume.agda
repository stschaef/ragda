-- `AccProjResume` with `s`'s field `false`: the resumed problem must still
-- pick `S.f`, and then `T false` is empty.
module RejProjResume where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

record R : Set where
  field f : Bool
open R

record S : Set where
  field f : Bool
open S

s : S
s = record { f = false }

app : {A : Set} → (A → Bool) → A → Bool
app g x = g x

bad : T (app (λ x → f x) s)
bad = unit
