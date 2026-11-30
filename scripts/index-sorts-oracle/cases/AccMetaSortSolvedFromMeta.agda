-- An unascribed binder whose type meta is solved by another meta: its sort
-- meta must be solved too (Sort.hs:202), or the file ends with an open meta.
module AccMetaSortSolvedFromMeta where

open import Agda.Primitive

data Box {a} {A : Set a} : A → Set a where
  box : ∀ x → Box x

postulate
  f : ∀ {a} {A : Set a} x → Box {A = A} x
