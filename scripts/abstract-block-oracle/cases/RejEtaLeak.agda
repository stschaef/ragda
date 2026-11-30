module RejEtaLeak where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

abstract
  record Pair : Set where
    constructor _,_
    field
      fst snd : Bool

  mk : Bool → Bool → Pair
  mk = _,_

  first : Pair → Bool
  first = Pair.fst

  second : Pair → Bool
  second = Pair.snd

-- Eta for an abstract record must not hold outside the block.
leak : (p : Pair) → p ≡ mk (first p) (second p)
leak p = refl
