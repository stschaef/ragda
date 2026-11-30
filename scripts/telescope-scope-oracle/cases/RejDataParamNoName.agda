module RejDataParamNoName where

data D {A : Set} : Set
data D {C = X} where
  mk : X → D
