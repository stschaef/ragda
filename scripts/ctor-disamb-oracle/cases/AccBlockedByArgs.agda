-- The target is a meta that nothing else will ever solve (`P`'s implicit
-- `X`), so only `disambiguateByArgs` can decide.  `n : Nat` is an `A.Def`, its
-- type head is `Nat`; `A.c`'s visible-domain skeleton is `[Bool]` and `B.c`'s
-- is `[Nat]`, so `match` keeps `B.c` alone and upstream decides on it.  The
-- wrong pick (`A.c`) is a type error on `n`, so exit 0 means `B.c`.
module AccBlockedByArgs where

data Bool : Set where
  true false : Bool

data Nat : Set where
  zero : Nat

data A : Set where
  c : Bool → A

data B : Set where
  c : Nat → B

n : Nat
n = zero

postulate
  P : {X : Set} → X → Set
  p : {X : Set} (x : X) → P x

ok : P (c n)
ok = p _
