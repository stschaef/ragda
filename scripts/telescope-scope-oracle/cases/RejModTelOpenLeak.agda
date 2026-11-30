module RejModTelOpenLeak where

module Star where
  S : Set₁
  S = Set

module N (open Star) (A : S) where
  B : S
  B = A

-- `open Star` in N's telescope lives in N's wrapper only (agda: NotInScope S).
postulate z : S
