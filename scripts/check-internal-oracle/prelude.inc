-- Shared prelude for the `checkInternal` oracle.  One self-contained file per
-- case (spliced by `scripts/check-internal-oracle.sh`), because this port does
-- not typecheck imports yet and a two-file test would measure the wrong thing.
-- Modelled on `scripts/with-oracle/prelude.inc`.

data Bool : Set where
  true false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

-- `w : T e` typechecks iff `e` reduced to `true`, and `w : S e` iff it reduced
-- to `false`.  The *swapped sibling* of each case is what turns "it was
-- accepted" into "it chose the right value" -- a type error alone cannot tell
-- the two apart.
T : Bool → Set
T true  = Unit
T false = Empty

S : Bool → Set
S true  = Empty
S false = Unit

not : Bool → Bool
not true  = false
not false = true

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# BUILTIN NATURAL Nat #-}

data _==_ {A : Set} (x : A) : A → Set where
  refl : x == x
