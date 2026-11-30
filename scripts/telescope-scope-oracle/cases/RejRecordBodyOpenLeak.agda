module RejRecordBodyOpenLeak where

module Star where
  S : Set₁
  S = Set

record R : Set₁ where
  open Star
  field f : S

postulate z : S
