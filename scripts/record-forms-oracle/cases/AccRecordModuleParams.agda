-- Declarations of a parameterised record's body take the parameters
-- (hidden) and the record value; a field name inside the body is the
-- projection of that value (Rules/Record.hs checkProjs -> checkDecl).
module AccRecordModuleParams where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record Exist {A : Set} (P : A → Set) : Set where
  field witness : A
  x = witness
  field proof : P x
  silly : Nat → Nat
  silly zero = zero
  silly (suc n) = silly n
  get : A
  get = witness

data IsTwo : Nat → Set where
  two : IsTwo 2

e : Exist IsTwo
e = record { witness = 2 ; proof = two }

t1 : Exist.get e ≡ 2
t1 = refl

t2 : Exist.x e ≡ Exist.witness e
t2 = refl

t3 : Exist.silly e 5 ≡ 0
t3 = refl

t4 : Exist.get {P = IsTwo} e ≡ 2
t4 = refl
