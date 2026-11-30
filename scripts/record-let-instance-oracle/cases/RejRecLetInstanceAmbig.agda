-- The let-bound instance is a *candidate*: together with the instance
-- parameter `q` there are two, the goal stays unsolved, and agda rejects.
-- A search that did not collect the let-bound one would pick `q` and accept.
module RejRecLetInstanceAmbig where

record R : Set₁ where
  field
    A : Set

open R {{...}}

record S (r : R) {{q : R}} : Set where
  instance i = r
  field f : A
