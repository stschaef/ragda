-- A data type cannot be declared in LockUniv (checkDataSort / Data.hs).
module RejLockUnivData where

primitive
  primLockUniv : Set₁

data D : primLockUniv where
  c : D
