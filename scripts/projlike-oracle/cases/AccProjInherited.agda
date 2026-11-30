module AccProjInherited where
open import Agda.Builtin.Bool

data Empty : Set where
record Unit : Set where
T : Bool → Set
T true  = Unit
T false = Empty

-- Issue #2422's shape: S re-exports R's field `f` (as the composition
-- `R.f ∘ S.r`, a non-projection that the scope checker still overloads).
-- Its first argument is the S itself, so it is a candidate of record S as
-- it stands; projection-likeness (ProjectionLike.hs, unported) would read
-- the same argument.  Pinned with T: `s .f` must be the S's inner R's f.
record R : Set where
  field f : Bool

record S : Set where
  field
    r : R
    g : Bool
  open R r public

open R
open S

s : S
s = record { r = record { f = true } ; g = false }

ok : T (s .f)
ok = _
