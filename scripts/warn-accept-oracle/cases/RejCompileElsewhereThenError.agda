module RejCompileElsewhereThenError where

open import WABool

{-# COMPILE GHC Bool = data Bool (True | False) #-}

-- The warning does not end the check: this is still an error.
t : Bool
t = Bool
