module AccConPatternCopyRightParams where
-- The twin of RejConPatternCopyWrongParams: the copy's fixed parameter is the
-- target's, so the copy disambiguates to the original constructor `M.c`.
-- Pinned by refl: the match really binds the field.

data Bool : Set where
  true false : Bool

data _==_ {A : Set} (x : A) : A -> Set where
  refl : x == x

module M (b : Bool) where
  data D : Set where
    c : Bool -> D

open M true

get : M.D true -> Bool
get (c x) = x

_ : get (M.c false) == false
_ = refl

_ : get (M.c true) == true
_ = refl
