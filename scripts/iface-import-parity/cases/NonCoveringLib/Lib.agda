-- `{-# NON_COVERING #-}` (Rules/Decl.hs:881, Coverage.hs:207-212): the partial
-- definition is accepted and its image is written; the missing case is stuck
-- for an importer, warm (out of the image) exactly as cold.
module Lib where

open import Agda.Builtin.Bool

data Unit : Set where
  tt : Unit

{-# NON_COVERING #-}
F : Bool → Set
F true = Unit

{-# NON_COVERING #-}
f : Bool → Bool
f true = false
