-- The clash is between two imports; agda stops there, before this
-- module's own type error.
module RejCoinfectiveInImportThenError where

open import PostMidSafe
open import PostLow

data ⊥ : Set where

x : ⊥
x = zero
