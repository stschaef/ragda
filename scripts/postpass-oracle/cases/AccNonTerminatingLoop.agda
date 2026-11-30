module AccNonTerminatingLoop where

postulate A : Set

{-# NON_TERMINATING #-}
f : A → A
f x = f x
