module RejConstructorFromClosedModule where
-- tag: ConstructorPatternInWrongDatatype
-- Issue62: after `open A` inside B, B's `a` is the only `a` in scope.

module A where
  data A : Set where
    a : A

module B where
  open A
  data B : Set where
    a : B

open B

foo : A.A -> A.A
foo a = a
