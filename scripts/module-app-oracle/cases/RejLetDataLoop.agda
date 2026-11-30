-- Fail/Issue7751 through a let: a copied *datatype* whose clause mentions
-- the definition being defined.  agda: [TerminationIssue].
module RejLetDataLoop where

module M (X : Set) where
  data X' : Set where

Bad : Set
Bad = let open M Bad in X'
