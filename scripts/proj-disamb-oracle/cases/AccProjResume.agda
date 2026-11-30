-- The principal argument's type is a meta when the projection is checked:
-- in `app (λ x → f x) s`, `x : ?A` until the second argument solves
-- `?A := S`.  Upstream postpones the application as a
-- `CheckProjAppToKnownPrincipalArg` problem and resumes it; exit 0 means
-- the resumed problem picked `S.f` and `T (S.f s)` reduced to `T true`.
-- `RejProjResume` is the same with `s`'s field flipped.
module AccProjResume where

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
s = record { f = true }

app : {A : Set} → (A → Bool) → A → Bool
app g x = g x

ok : T (app (λ x → f x) s)
ok = unit
