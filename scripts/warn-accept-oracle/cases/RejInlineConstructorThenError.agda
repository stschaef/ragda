module RejInlineConstructorThenError where

data Unit : Set where
  tt : Unit

data Empty : Set where

{-# INLINE tt #-}

-- The useless pragma marks nothing and excuses nothing.
f : Empty
f = tt
