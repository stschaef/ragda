module AccPLBasic where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- `get` is projection-like in its `P A n` argument (ProjectionLike.hs:251):
-- the parameters A and n are dropped from every stored application and
-- recovered from the principal argument's type.
record P (A : Set) (n : Nat) : Set where
  constructor mk
  field the : A
open P

get : (A : Set) (n : Nat) → P A n → A
get A n p = the p

-- Reduction through the dropped-parameter clause.
t1 : get Bool 3 (mk true) ≡ true
t1 = refl

-- A stuck application, compared with itself and with what it unfolds to.
t2 : (p : P Bool 2) → get Bool 2 p ≡ the p
t2 p = refl

t3 : (p : P Nat 0) → get Nat 0 p ≡ get Nat 0 p
t3 p = refl

-- Nested: the principal argument is itself a projection-like application.
wrap : (A : Set) → A → P A 0
wrap A a = mk a

nest : (q : P (P Bool 1) 5) → get Bool 1 (get (P Bool 1) 5 q) ≡ the (the q)
nest q = refl

-- Conversion of two stuck applications with different principal arguments
-- that are equal.
t4 : (p q : P Bool 1) → p ≡ q → get Bool 1 p ≡ get Bool 1 q
t4 p .p refl = refl
