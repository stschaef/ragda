-- Succeed/Issue2289 and Issue2290: the sort meta of a data or record type
-- is solved by a later member of the mutual block, so checkDataSort must
-- postpone (CheckDataSort) rather than give up.  The equations pin the
-- solutions: D a and T both live in Set.
module AccDataSortPostponed where

open import Agda.Builtin.Equality

postulate
  A : Set
  a : A
  F : Set → Set

mutual
  record T : _ where
  FT = F T

mutual
  data D : A → _ where
  FD = F (D a)

pinT : Set
pinT = T

pinD : Set
pinD = D a
