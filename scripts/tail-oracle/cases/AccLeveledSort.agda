module AccLeveledSort where

open import Agda.Primitive

postulate
  l : Level

T : Set (lsuc l)
T = Set l

U : Setω
U = (k : Level) → Set k
