module RewriteOff where

-- UselessPragma from the scope checker: printed at the declaration.
postulate A : Set
{-# REWRITE #-}
