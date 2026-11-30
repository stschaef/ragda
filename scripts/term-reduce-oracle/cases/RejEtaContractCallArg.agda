-- Twin of AccEtaContractCallArg: `(fst y , snd x)` is not an eta redex, so
-- the argument is a new list of the same length and the call does not
-- decrease.
module RejEtaContractCallArg where

open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool

f : List (Σ Bool (λ _ → Bool)) → Bool
f [] = true
f (x ∷ []) = true
f (x ∷ y ∷ xs) = f ((fst y , snd x) ∷ y ∷ xs)
