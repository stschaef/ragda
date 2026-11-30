module AccCopatternHeadIsField where
-- The twin of RejCopatternHeadIsLocalVar: no local `f`, so `f` is the field.

record R : Set2 where
  field
    f : Set1
open R

test : (g : R -> Set1) -> R
test g = bla where
  bla : R
  f bla = Set
