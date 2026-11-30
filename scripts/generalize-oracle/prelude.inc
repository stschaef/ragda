data N : Set where
  zero : N
  suc  : N -> N

data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

data Vec (A : Set) : N -> Set where
  nil  : Vec A zero
  cons : {n : N} -> A -> Vec A n -> Vec A (suc n)

-- The discriminator.  `w : T (f ...)` typechecks iff `f` produced `true`, and
-- the swapped sibling `S` must not.  Used to see *which* generalised binder a
-- use of a `variable` picked up, rather than merely that the file was accepted.
T : Bool -> Set
T true  = Unit
T false = Empty

S : Bool -> Set
S true  = Empty
S false = Unit
