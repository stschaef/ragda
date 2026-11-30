-- `AccResumeBlocked` with `isSuc` flipped and nothing else: the resumed
-- problem must still pick `Nat.suc`, and then `T false` is empty.  Exit 0 here
-- would mean the postponed application was never resumed, or `T _` was never
-- reduced.
module RejResumeBlocked where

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
isSuc zero    = true
isSuc (suc _) = false

bad : T (app (suc zero) isSuc)
bad = unit
