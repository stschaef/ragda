-- A record expression giving a field the wrong type.
--
-- The point is not that a type error is reported -- it is that the expression
-- is checked against the FIELD's type at all.  A checker that inferred each
-- field's expression and never compared it to the telescope entry would
-- accept this.
module RejRecFieldType where

postulate A B : Set
postulate a : A
postulate b : B

record R : Set where
  field
    f : A
    g : A

r : R
r = record { f = a ; g = b }
