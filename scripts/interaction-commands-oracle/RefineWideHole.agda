-- Issue #8197: refine with an expression containing `?`, wider than its
-- hole.  The appended `?`s number after the one inside the expression.
postulate
  A B C : Set
  g : A → B
  f : B → B → C
  h : A → B → C → A

foo : C
foo = {!!}

bar : A
bar = {!!}
