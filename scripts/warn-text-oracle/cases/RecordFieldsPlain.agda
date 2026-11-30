module RecordFieldsPlain where

-- The twin of RecordFieldWarnings: every field once, none alien.
postulate X : Set

record D : Set where
  field x : X

record P : Set where
  field
    a b : X

d1 : X → D
d1 x = record { x = x }

p1 : X → P
p1 x = record { b = x ; a = x }

u1 : P → X → P
u1 p x = record p { a = x }
