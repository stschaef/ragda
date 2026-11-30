module RejConExprNoTarget where
-- tag: ConstructorDoesNotTargetGivenType
-- `c` is a constructor of A and of B, but the expected type is C (badCon,
-- Rules/Application.hs:1214).

data A : Set where
  c : A

data B : Set where
  c : B

data C : Set where
  d : C

x : C
x = c
