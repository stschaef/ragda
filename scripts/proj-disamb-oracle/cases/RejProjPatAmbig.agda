-- **Must-fail row.**  `Fail/Issue1976-constraints3`'s shape: two
-- instantiations `M _` and `M _` of one module, so both `F`s need a meta
-- solved to fit `M.R B`.  The first pass (no new constraints) keeps neither;
-- the second keeps both: `[AmbiguousProjection]`.  A port that took the
-- head of the second pass would accept this.
module RejProjPatAmbig where

postulate
  A B : Set

module M (_ : Set) where
  record R : Set₂ where
    field
      F : Set₁
  open R public

open M _
open M _

test : M.R B
F test = Set
