module RejDataParamInstNameBare where

-- The name matches but the hiding does not: only the sameHiding test of
-- insertImplicit rejects it (agda: NoParameterOfName).
open import Agda.Builtin.Nat

data D {{n : Nat}} : Set
data D {n = m} where
  mk : D
