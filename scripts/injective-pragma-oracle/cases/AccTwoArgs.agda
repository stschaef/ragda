module AccTwoArgs where
-- A two-argument injective postulate; both argument equations are solved,
-- and the second component is used.
open import Agda.Builtin.Equality

postulate
  P : Set → Set → Set

{-# INJECTIVE P #-}

snd : {A B C E : Set} → P A B ≡ P C E → B ≡ E
snd refl = refl
