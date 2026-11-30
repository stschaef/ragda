module Main where
open import Re

-- An overapplied synonym from an imported module: rejected whether `Syn` is
-- checked or installed from its interface.
f : Nat → Nat
f (two x) = x
f n       = n
