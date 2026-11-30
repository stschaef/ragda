module ExactSplitCatchall where

data B : Set where
  t f : B

g : B → B → B
g t t = t
{-# CATCHALL #-}
g _ _ = f
