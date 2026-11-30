module RejNoEtaRecordMatch where

open import Agda.Builtin.Equality

postulate
  A : Set
  a : A

record R : Set where
  constructor con
  no-eta-equality
  field
    X Y : A

foo : R → A
foo (con x y) = x

bar : R
bar .R.X = a
bar .R.Y = a

test : foo bar ≡ a
test = refl
