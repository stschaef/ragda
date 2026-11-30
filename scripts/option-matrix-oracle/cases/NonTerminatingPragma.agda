module NonTerminatingPragma where

{-# NON_TERMINATING #-}
f : Set → Set
f x = f x
