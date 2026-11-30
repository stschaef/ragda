-- **Must-fail row.**  `RejProjPatAmbig` with both module metas solved
-- *later* (by `s1` and `s2`), so the only reason left to reject is the
-- ambiguity itself.  At `test` neither `F` fits `M.R B` without solving a
-- meta (first pass: none), and both do with it (second pass: two), so
-- `agda` 2.9.0 reports `[AmbiguousProjection]`.  A port that took the head
-- of the second pass would accept this file.
module RejProjPatAmbigSolved where

postulate
  B : Set

module M (_ : Set) where
  record R : Set₂ where
    field
      F : Set₁
  open R public

module M1 = M _
module M2 = M _
open M1
open M2

test : M.R B
F test = Set

s1 : M1.R → M.R B
s1 r = r

s2 : M2.R → M.R B
s2 r = r
