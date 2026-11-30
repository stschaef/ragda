{-# OPTIONS --cubical #-}
-- A path constructor matched at the wrong index: `sq i : W true`, the
-- argument is `W false`.  The constructor's indices are read off its
-- type under the path (telViewPathBoundary), and `true ≟ false` fails:
-- ImpossibleConstructor.
module RejIxHITIndexMismatch where
open import IxHITBase

data W : Bool → Set where
  a  : W true
  b  : W false
  sq : a ≡ a

k : W false → Nat
k b = 0
k (sq i) = 1
