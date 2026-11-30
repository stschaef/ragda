{-# OPTIONS --omega-in-omega #-}
module RejTooManyArgumentsToSort where

open import Agda.Primitive

postulate
  l : Level

-- An error warning: checking goes on with the extra argument ignored, and
-- the module is rejected at its end.
T : Set (lsuc l) l
T = Set l
