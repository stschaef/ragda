module RejDataTelOpen where

-- No let in a data telescope (ensureNoLetStms, IllegalLetInTelescope).
module M (A : Set) where
  postulate a : A

data D (A : Set) (let module N = M A) (x : A) : Set where
  c : D A x
