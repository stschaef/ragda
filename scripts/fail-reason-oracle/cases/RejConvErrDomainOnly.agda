module RejConvErrDomainOnly where
-- tag: UnequalTypes
-- The twin of the hidden-argument rows: a domain mismatch with no implicit
-- argument around it.  `seek` drops the ConvDom frame and the error stays a
-- type comparison.

postulate
  A B C : Set

f : (A -> C) -> C
f = λ g -> g _

g : (B -> C) -> C
g = f
