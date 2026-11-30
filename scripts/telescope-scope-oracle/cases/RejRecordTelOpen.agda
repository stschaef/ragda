module RejRecordTelOpen where

-- No let in a record telescope (ensureNoLetStms, IllegalLetInTelescope).
module M (A : Set) where
  postulate a : A

record R (A : Set) (open M A) (x : A) : Set where
  field y : A
