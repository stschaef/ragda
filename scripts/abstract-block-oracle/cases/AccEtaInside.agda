module AccEtaInside where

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

  -- RejEtaLeak's statement, proved inside the block.
  ok : (p : Pair) → p ≡ mk (first p) (second p)
  ok p = refl
