module AttachedCheckPragma where

-- The twin of DanglingCheckPragmas: a TERMINATING pragma before a function
-- prints nothing.
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# TERMINATING #-}
f : Nat → Nat
f n = f n
