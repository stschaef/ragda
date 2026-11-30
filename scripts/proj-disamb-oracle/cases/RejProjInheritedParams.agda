module RejProjInheritedParams where
open import Agda.Builtin.Bool

data Empty : Set where
record Unit : Set where
T : Bool → Set
T true  = Unit
T false = Empty

-- ccl Cubical.Algebra.AbGroup.Base's shape (`open IsMonoid isMonoid
-- public` in a *parameterised* record): the re-exported `f` of S has the
-- record's parameter `b` before the S argument, so upstream reaches it only
-- once makeProjection (ProjectionLike.hs) has made it projection-like.  This
-- port does not, and refuses (86) rather than drop the candidate and report
-- "no matching candidate".  The row is the Rej half (the inner f is false);
-- its Acc twin is an OVER-REJECT until ProjectionLike.hs is ported.
record R (b : Bool) : Set where
  field f : Bool

record S (b : Bool) : Set where
  field
    r : R b
  open R r public

open R
open S

s : S true
s = record { r = record { f = false } }

ok : T (s .f)
ok = _
