module DanglingCheckPragmas where

-- InvalidTerminationCheckPragma and InvalidCoverageCheckPragma: a
-- TERMINATING and a NON_COVERING pragma that precede no function (the
-- nicifier's warnings, no frame).
data Unit : Set where
  tt : Unit

{-# TERMINATING #-}
{-# NON_COVERING #-}
