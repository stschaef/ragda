-- `coerce` blocks its term on the comparison's problem (Conversion.hs:1311,
-- `blockTerm t2`).  Beta's body is therefore a blocked meta, not Alpha's
-- meta, and `refl` below must not solve Alpha := false through it.  This is
-- Fail/Issue1258; it was a wrong accept once constraints parked on a problem
-- could be woken.
module RejBlockedCoerce where

data _==_ {A : Set}(x : A) : A -> Set where
  refl : x == x

data Bool : Set where
  true false : Bool

postulate f : (A : Set) -> A -> Bool

Foo : Bool -> Set
Foo true = Bool
Foo false = Bool

Alpha : Bool
Beta : Foo Alpha

test : f (Foo Alpha) Beta == f Bool false

Alpha = _
Beta = Alpha
test = refl
