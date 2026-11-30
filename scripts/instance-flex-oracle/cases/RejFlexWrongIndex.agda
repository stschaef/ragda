module RejFlexWrongIndex where
-- The flex candidate is offered for goal B too, and fails: F d never
-- reduces to B, so no instance; agda reports the meta unsolved.
postulate
  A B : Set

data D : Set where
  con : D

F : D → Set
F con = A

postulate
  instance i : {d : D} → F d

it : {X : Set} {{_ : X}} → X
it {{x}} = x

y : B
y = it
