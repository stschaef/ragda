-- `AccOccursPiSort` one universe up: the reduced `piSort` is `Set₁`, so
-- `T y` is not a `Set`.  A sort reduced to the wrong level accepts this.
module RejOccursPiSortLevel where

postulate
  A : Set
  P : A → Set
  Q : (y : A) → P y → Set₁

T : A → _
T y = (z : P y) → Q y z

check : A → Set
check y = T y
