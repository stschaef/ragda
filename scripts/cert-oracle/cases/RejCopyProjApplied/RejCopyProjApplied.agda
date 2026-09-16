-- The swapped sibling of `AccCopyProjApplied`: `Mk.p` is `false`, so
-- `T Mk.p = Empty` and `w = unit` must be rejected.  If this one is accepted
-- the copied projection is reducing to the wrong field or the wrong record
-- value -- which is the failure a transcription of `dropCommon` that is off by
-- one argument would produce, and which no plain type error would name.
module RejCopyProjApplied where

%PRELUDE%

record R (A : Set) : Set where
  constructor mkR
  field p : A
open R

module Mk = R {Bool} (mkR false)

w : T Mk.p
w = unit
