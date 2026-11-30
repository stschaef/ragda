-- A blocked target that unblocks later: `suc zero` is checked against `?A`,
-- which only the *next* argument (`isSuc : Nat → Bool`) solves.  Upstream's
-- `resolveAmbiguousConstructor` tries the argument skeleton (`zero` is a
-- constructor, so `[Nothing]`: no decision), postpones the whole application
-- as a `DisambiguateConstructor` problem, and resumes it once `?A := Nat`.
-- `T (app …)` reduces to `T (isSuc (suc zero))`, so exit 0 means the resumed
-- problem really picked `Nat.suc`.  `RejResumeBlocked` is this file with the
-- tested Boolean flipped.
module AccResumeBlocked where

data Bool : Set where
  true false : Bool

data Empty : Set where

record Unit : Set where
  constructor unit

T : Bool → Set
T true  = Unit
T false = Empty

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc  : {n : Nat} → Fin n → Fin (suc n)

app : {A : Set} → A → (A → Bool) → Bool
app x f = f x

isSuc : Nat → Bool
isSuc zero    = false
isSuc (suc _) = true

ok : T (app (suc zero) isSuc)
ok = unit
