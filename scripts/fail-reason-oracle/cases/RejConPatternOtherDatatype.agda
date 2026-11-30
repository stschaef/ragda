module RejConPatternOtherDatatype where
-- tag: ConstructorPatternInWrongDatatype
-- `b` is not a constructor of `A` (`conSrcCon` not in `dataCons`).

data A : Set where
  a : A

data B : Set where
  b : B

f : A -> A
f b = a
