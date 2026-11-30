module AccInlineConstructor where

data Unit : Set where
  tt : Unit

{-# INLINE tt #-}

f : Unit
f = tt
