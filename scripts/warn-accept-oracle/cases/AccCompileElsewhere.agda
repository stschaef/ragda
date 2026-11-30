module AccCompileElsewhere where

open import WABool

{-# COMPILE GHC Bool = data Bool (True | False) #-}

t : Bool
t = true
