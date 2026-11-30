-- The twin of AccSameMetaPure.  The pure fallback blocks `_P _m =< _P false`;
-- once `_m := true` and `_P := T`, it is `Unit =< Empty`, which fails.
-- Treating the pure comparison's block as success (instead of
-- `patternViolation`) makes this a WRONG-ACCEPT.
module RejSameMetaPure where

data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

T : Bool -> Set
T true  = Unit
T false = Empty

data Eq {A : Set₁} (x : A) : A -> Set where
  refl : Eq x x

data EqB (x : Bool) : Bool -> Set where
  reflB : EqB x x

postulate
  g : {P : Bool -> Set} {m : Bool} -> (P m -> P false) -> EqB m true ->
      Eq P T -> Set

x : Set
x = g (\ z -> z) reflB refl
