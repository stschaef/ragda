{-# OPTIONS --no-load-primitives #-}
-- Without the primitive modules nothing named Set is in scope
-- (optImportSorts = _optImportSorts && optLoadPrimitives, Base.hs:432).
module RejNlpSetNotInScope where

{-# BUILTIN TYPE Type #-}

data Bool : Set where
  true false : Bool
