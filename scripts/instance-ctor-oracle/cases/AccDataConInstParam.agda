module AccDataConInstParam where

-- A parameterised data type: upstream registers the constructor at its type
-- in the parameter context (`addTypedInstance kwr c t`, Rules/Data.hs:356),
-- and the parameter is supplied by unification at the use site.

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool → Set
T true  = Unit
T false = Empty

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

data P (A : Set) : Set where
  instance
    p : P A

need : (A : Set) {{_ : P A}} → Bool
need _ = true

w : T (need Nat)
w = unit
