module Main where
open import Lib

T : Set
T = natToNat

f : T
f x = suc x

_ : f 1 ≡ 2
_ = refl

-- Only now is Nat respelled.  The marks of a run go into the images written
-- when it ends; one made here must not reach the image of Lib, or the warm
-- run starts with a mark the cold run did not have when `T` was checked.
import Agda.Builtin.Nat as N renaming (Nat to Hombre)

g : N.Hombre → Nat
g x = x

