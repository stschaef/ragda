module RecordFieldWarnings where

-- DuplicateFields and TooManyFields (orderFields, Records.hs:63), under the
-- CheckExprCall of the record expression or update: one duplicate, two
-- duplicates, one alien field with fields missing, several aliens, an alien
-- duplicate (both warnings at one range), and the same in a record update.
postulate X : Set

record D : Set where
  field x : X

record P : Set where
  field
    a b : X

d1 : X → X → D
d1 x y = record { x = x ; x = y }

p1 : X → P
p1 x = record { a = x ; b = x ; a = x ; b = x }

d2 : X → D
d2 x = record { x = x ; y = x }

p2 : X → P
p2 x = record { a = x ; b = x ; c = x ; d = x }

record E : Set₁ where

e1 : E
e1 = record { f = Set ; f = Set }

u1 : P → X → P
u1 p x = record p { c = x }

u2 : P → X → P
u2 p x = record p { a = x ; a = x ; z = x }
