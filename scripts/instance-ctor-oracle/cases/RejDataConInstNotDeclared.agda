module RejDataConInstNotDeclared where

-- Only constructors in an `instance` block are candidates: `e` is not one,
-- so the goal `E` has no candidate (registering every data constructor
-- would accept this).

data E : Set where
  e : E

data D : Set where
  instance
    b : D

get : {{x : E}} → E
get {{x}} = x

y : E
y = get
