module RejTwoArgsSwapped where
-- AccTwoArgs, claiming the wrong pair of arguments equal.
open import Agda.Builtin.Equality

postulate
  P : Set → Set → Set

{-# INJECTIVE P #-}

bad : {A B C E : Set} → P A B ≡ P C E → A ≡ E
bad refl = refl
