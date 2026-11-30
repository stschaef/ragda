module AccOpenNestedSameName where
-- `open A` resolves `A` before opening it (checkOpen), so the sub-module
-- `A.A` (here a datatype module) is not yet in scope and `A` is unambiguous.

module A where
  data A : Set where
    a : A

module B where
  open A

open A

x : A
x = a
