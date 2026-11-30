module RejMissingInstanceField where
-- tag: InstanceNoCandidate
-- Issue2288: a copattern definition with no clause for an instance field
-- gets that clause from instance search (Coverage.hs inferMissingClause);
-- with no candidate, that search fails with InstanceNoCandidate, never a
-- CoverageIssue.

record Eq (A : Set) : Set1 where
  field
    _==_ : A -> A -> Set

data N : Set where
  z : N

record Setoid : Set1 where
  field
    Carrier : Set
    {{eq}} : Eq Carrier
open Setoid

NS : Setoid
Carrier NS = N
