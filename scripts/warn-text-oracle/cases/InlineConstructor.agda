module InlineConstructor where

-- UselessPragma: INLINE and NOINLINE on a data constructor and on a data
-- type (Rules/Decl.hs:842-848), each with the CheckPragma frame.
data Unit : Set where
  tt : Unit

{-# INLINE tt #-}
{-# NOINLINE tt #-}
{-# INLINE Unit #-}

f : Unit
f = tt
