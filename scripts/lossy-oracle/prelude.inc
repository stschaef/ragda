data Bool : Set where
  true  : Bool
  false : Bool

data Unit : Set where
  unit : Unit

data Empty : Set where

-- The discriminator.  A wrongly-solved meta usually still yields a well-typed
-- term, so a case has to *use* the solution to see which one was picked:
-- `T ?b` is inhabited by `unit` exactly when `?b` is `true`.
T : Bool -> Set
T true  = Unit
T false = Empty

-- The lossy head.  `f` matches on its argument -- so the polarity analysis
-- does *not* mark that argument `Nonvariant`, and `compareElims` really does
-- compare it -- but the result does not depend on it.  That is what makes the
-- first-order approximation genuinely lossy on `f`: `f u` and `f v` are
-- definitionally equal for *every* `u` and `v`, and the full comparison sees
-- that, while the approximation compares `u` with `v`.
f : Bool -> Bool
f true  = true
f false = true

-- Two arguments, both used (`x` is matched, `y` is passed to `f`), so neither
-- is `Nonvariant`, and the result is still constant.
m : Bool -> Bool -> Bool
m true  y = f y
m false y = f y

-- One argument matched, one genuinely unused: the polarity analysis marks the
-- second `Nonvariant` and `compareElims` skips it.
k : Bool -> Bool -> Bool
k true  y = true
k false y = true

postulate
  P : Bool -> Set
