module RejDisplayPatSynWrong where
open import Agda.Builtin.Equality
data D : Set where
  C c : D
  g : D → D
pattern C′ = C
{-# DISPLAY C′ = C′ #-}
{-# DISPLAY g C′ = c #-}
test : C ≡ g C
test = refl
