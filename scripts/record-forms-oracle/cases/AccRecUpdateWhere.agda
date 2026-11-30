-- `record e where …` (checkRecordWhere's checkUpdate, Rules/Term.hs:1415):
-- fields not assigned come from the old value by projection.  `f` is at an
-- unknown type with two candidate records, so the old value's inferred type
-- decides it (tryinfer, Rules/Term.hs:1333).
module AccRecUpdateWhere where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

record R : Set where
  field
    a b c : Nat

r : R
r = record { a = 1 ; b = 2 ; c = 3 }

r' : R
r' = record r where
  n = 4
  b = n * n

_ : r' ≡ record { a = 1 ; b = 16 ; c = 3 }
_ = refl

record S : Set where
  field
    a : Nat
    b : Bool

record T : Set where
  field
    a : Nat
    b : Nat

s : S
s = record { a = 1 ; b = true }

f : _
f = record s where
  a = 5

_ : S.b f ≡ true
_ = refl

_ : S.a f ≡ 5
_ = refl
