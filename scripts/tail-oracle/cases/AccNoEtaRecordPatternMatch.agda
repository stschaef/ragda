module AccNoEtaRecordPatternMatch where

open import Agda.Builtin.Equality

postulate
  A : Set
  a : A

record R : Set where
  constructor con
  no-eta-equality
  pattern
  field
    X Y : A

foo : R → A
foo (con x y) = x

test : foo (con a a) ≡ a
test = refl
