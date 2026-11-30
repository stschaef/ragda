module RejCopatternHeadIsLocalVar where
-- tag: CopatternHeadNotProjection
-- CopatternWithoutFieldName: the parser takes `f` for the field, but the
-- local `f` shadows it, so the copattern head is not a projection.

record R : Set2 where
  field
    f : Set1
open R

test : (f : R -> Set1) -> R
test f = bla where
  bla : R
  f bla = Set
