module CompileHere where

-- The twin of CompileElsewhere: the pragma is in the module of the
-- definition (or a parent of it), so nothing is printed.
data Bool : Set where
  true false : Bool

module M where
  data B : Set where
    b : B

{-# COMPILE GHC Bool = data Bool (True | False) #-}
{-# COMPILE GHC M.B = data B (B) #-}
