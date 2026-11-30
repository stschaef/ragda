module AccDanglingCheckPragmas where

data Unit : Set where
  tt : Unit

{-# TERMINATING #-}
{-# NON_COVERING #-}
