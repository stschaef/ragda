module AccWithOnEtaExpandedLocal where
-- The twin of RejWithOnEtaExpandedParam: the contracted variable is a
-- clause variable, on which `with` is allowed.

data One : Set where
  one : One

record Wrap (A : Set) : Set where
  constructor wrap
  field wrapped : A
open Wrap

g : Wrap One -> One
g x with wrap (wrapped x)
g x | _ = one
