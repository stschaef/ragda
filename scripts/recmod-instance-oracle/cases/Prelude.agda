module Prelude where

-- Self-contained on purpose: `Agda.Builtin.Bool` carries a `COMPILE` pragma,
-- which `pipeline::certifiable` refuses, so importing it would stop every case
-- at exit 86 for a reason that has nothing to do with record module instances.
data Bool : Set where
  true  : Bool
  false : Bool

-- `Yes` is a *data* type with one constructor, deliberately not an eta record.
-- With `record Unit` here, `RejAmbiguousInstance` was accepted by `agda`
-- 2.9.0 and the suite said AGDA-MISMATCH: a record `C b A` whose only field
-- lands in `Unit` has every inhabitant definitionally equal by eta, so two
-- distinct postulated instances are not ambiguous at all.  A data type has no
-- eta, so the two candidates stay distinct and the ambiguity is real.
data Yes : Set where
  yes : Yes

data No : Set where

-- The discriminator.  `T b` is inhabited iff `b` reduces to `true`, so a case
-- that picks the *wrong* instance shows up as an accept/reject flip rather
-- than as a type error that would have fired either way.
T : Bool → Set
T true  = Yes
T false = No
