-- Shared prelude for the eta-record case-tree oracle.  Everything is in one
-- file per case (spliced by `scripts/eta-record-oracle.sh`) because this port
-- does not typecheck imports yet, so a two-file test would measure the wrong
-- thing.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

data Unit : Set where
  unit : Unit

data Empty : Set where

-- The which-value discriminator used throughout this project: `w : T e`
-- typechecks iff `e` really reduced to `true`, and `w : S e` iff it reduced to
-- `false`.  Here it answers "did `f p` reduce, and to *which* field", which a
-- plain `[UnequalTerms]` on `==` would also answer but less loudly.
T : Bool -> Set
T true  = Unit
T false = Empty

S : Bool -> Set
S true  = Empty
S false = Unit
