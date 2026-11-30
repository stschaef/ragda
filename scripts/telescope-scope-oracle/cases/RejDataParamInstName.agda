module RejDataParamInstName where

-- The name matches but the hiding does not (sameHiding a t).
data D {{A : Set}} : Set
data D {A = X} where
  mk : X → D
