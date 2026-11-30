module RejInstanceConVisibleField where

open import Agda.Builtin.Nat

record R : Set where
  instance constructor mk
  field n : Nat

postulate
  f : {{_ : R}} → Set

g : Set
g = f
