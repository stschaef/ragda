module PatternMatch where

data B : Set where
  t f : B

not : B → B
not t = f
not f = t
