{-# OPTIONS --sized-types #-}
module RejSizeLtInsertedLambda where
open import Agda.Builtin.Size
postulate
  A : Set
  f : ∀ {i} → ({j : Size< i} → A → A) → A
-- The hidden lambda inserted for {j : Size< i} steps under a possibly
-- empty type of sizes: EmptyTypeOfSizes (Rules/Term.hs:671 via doInsert).
g : ∀ {i} → A
g {i} = f {i} λ x → x
