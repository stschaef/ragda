-- The occurs check's `YesUnfold` pass reduces a solution's sort: the type
-- meta `_` (outside the anonymous binder of `A → _`) is solved by the sort
-- of `(z : P y) → Q y z`, whose `piSort` carries the domain `P y` until it
-- reduces.  Cubical.Foundations.Prelude's `J2`.
module AccOccursPiSort where

postulate
  A : Set
  P : A → Set
  Q : (y : A) → P y → Set

T : A → _
T y = (z : P y) → Q y z

-- `_` came out as `Set`.
check : A → Set
check y = T y
