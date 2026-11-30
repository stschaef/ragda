{-# OPTIONS --guarded #-}
-- With --guarded, LockUniv is a second candidate predecessor of Set₁, so
-- univSortEquals postpones (`not (propEnabled || guardedEnabled || ...)`,
-- Conversion.hs:1997) and agda reports UnsolvedConstraints
-- `univSort _8 = Set₁`.  Ignoring the flag here is a wrong accept.
module RejUnivSortNotInverted where

BEGIN = Set₁
END   = Set

mutual-block : BEGIN

L : Set₁
L = _

id : (A : L) → A → A
id A x = x

mutual-block = END
