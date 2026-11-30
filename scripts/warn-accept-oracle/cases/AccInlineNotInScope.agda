module AccInlineNotInScope where

data Unit : Set where
  tt : Unit

-- A name that is not in scope is the scope checker's warning, and the pragma
-- is dropped.
{-# INLINE nope #-}
