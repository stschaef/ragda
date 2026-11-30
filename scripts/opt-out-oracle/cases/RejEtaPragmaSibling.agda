module RejEtaPragmaSibling where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# ETA_EQUALITY #-}
record S : Set where
  coinductive
  field
    hd : Nat
    tl : S
record S' : Set where
  coinductive
  field
    hd' : Nat
    tl' : S'
open S'
_ : (s : S') → s ≡ record { hd' = hd' s ; tl' = tl' s }
_ = λ s → refl
