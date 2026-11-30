-- `instantiateFull`'s `etaOnce` (Reduce.hs:1629) on the call's arguments
-- (Termination/TermCheck.hs:925): `(fst y , snd y)` at an eta record
-- contracts to `y`, so `(fst y , snd y) ∷ xs` is the subterm `y ∷ xs` of the
-- pattern.  Cubical.Algebra.Group.Free's HasRedexInvLi has this shape, with
-- the pair coming from a solved implicit.
module AccEtaContractCallArg where

open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool

f : List (Σ Bool (λ _ → Bool)) → Bool
f [] = true
f (x ∷ []) = true
f (x ∷ y ∷ xs) = f ((fst y , snd y) ∷ xs)
