module RejPLWrongRecord where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

record Q (A : Set) : Set where
  constructor mkQ
  field it : A

get : (A : Set) (n : Nat) → P A n → A
get A n p = the p

-- A projection-like function applied at the wrong record.
bad : (q : Q Bool) → Bool
bad q = get Bool 0 q
