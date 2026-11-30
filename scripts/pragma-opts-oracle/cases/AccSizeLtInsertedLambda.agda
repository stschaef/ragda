{-# OPTIONS --sized-types #-}
module AccSizeLtInsertedLambda where
open import Agda.Builtin.Size
postulate
  A : Set
  f : ∀ {i} → ({j : Size< i} → A → A) → A
-- k : Size< i in context, so i is never zero and the insertion is fine.
g : ∀ {i} {k : Size< i} → A
g {i} = f {i} λ x → x
