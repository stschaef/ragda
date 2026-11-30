module AccFlexOnly where
-- The only candidate for goal A is filed under the reducible head F
-- (DiscrimTree FlexK); conversion inverts F, so d := con.
postulate
  A : Set

data D : Set where
  con : D

F : D → Set
F con = A

postulate
  instance i : {d : D} → F d

it : {{A}} → A
it {{x}} = x

x : A
x = it
