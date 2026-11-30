{-# OPTIONS --safe #-}
module AccEtaPragmaSafe where
open import Agda.Builtin.Nat
{-# ETA_EQUALITY #-}
record P : Set where
  field
    a b : Nat
