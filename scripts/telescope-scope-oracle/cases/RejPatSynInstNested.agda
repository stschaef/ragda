module RejPatSynInstNested where

-- Only an identifier *directly* in instance position counts
-- (propagateHidingInfo); one nested under a visible constructor does not.
data D : Set where
  z : D
  s : D → D
  c : {{D}} → D

pattern p {{d}} = c {{s d}}
