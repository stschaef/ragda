module CompileElsewhere where

-- UselessPragma: a COMPILE pragma outside the module of the definition it
-- names (Rules/Decl.hs:817), with the CheckPragma frame.  The second pragma
-- names it qualified, and has no text after the name.
open import WTBool
import WTBool as W

{-# COMPILE GHC Bool = data Bool (True | False) #-}
{-# COMPILE JS W.true #-}
