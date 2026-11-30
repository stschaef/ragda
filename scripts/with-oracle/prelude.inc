-- Shared prelude for the with-clause oracle.  Kept in one file per case
-- (spliced by `scripts/with-oracle.sh`) because this port does not typecheck
-- imports yet, so a two-file test would measure the wrong thing.

data Bool : Set where
  true false : Bool

-- A `data` rather than a `record` on purpose: `agda-cli`'s post-pass audit
-- cannot discharge termination for a signature that contains *both* a record
-- and a recursive function (`RecordData::terminates` is never written, so the
-- "termination ran" route fails and the acyclic route cannot help), and
-- `AccRec` needs a recursive function.  That limitation predates this module
-- and is not about `with`; using a `data` keeps the oracle measuring
-- with-abstraction.
data Unit : Set where
  unit : Unit

data Empty : Set where

-- The sharpest technique in the codebase for seeing *which* value something
-- bound: `w : T e` typechecks iff `e` reduced to `true`, and `w : S e` iff it
-- reduced to `false`.  Every Acc/Rej pair below that ends in `unit` is that
-- shape, and the *swapped sibling* is what makes it an oracle rather than a
-- smoke test.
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

data List (A : Set) : Set where
  []  : List A
  _::_ : A → List A → List A
