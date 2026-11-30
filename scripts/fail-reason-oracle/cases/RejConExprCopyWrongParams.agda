module RejConExprCopyWrongParams where
-- tag: UnequalTerms
-- Issue279: the ambiguous `tt` resolves to the copy from `open M Empty`
-- (its source constructor's data type is M.P); its target `P Empty tt` is
-- compared with `M.P Unit tt` before the argument (the early target check).

data Empty : Set where

data Unit : Set where
  tt : Unit

module M (A : Set) where
  data P : Unit -> Set where
    tt : A -> P tt

open M Empty using (tt)

bad : M.P Unit tt
bad = tt tt
