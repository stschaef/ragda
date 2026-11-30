module RejConArgNamesNoParameter where
-- tag: CannotApply
-- Issue799a: the parameters come from the expected type, so `{B = _}` is
-- checked against `D Set`, which is not a function type.

data D (A : Set1) : Set where
  d : D A

x : D Set
x = d {A = _}

y : D Set
y = d {B = _}
