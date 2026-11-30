{-# OPTIONS --cubical #-}
-- As AccGcDataTranspLoop with an odd number of flips claimed to be `false`:
-- the collector must not change what the evaluation computes.
module RejGcDataTranspLoop where
open import GcBase
open import Agda.Builtin.Nat

data Wrap (A : Set) : Set where
  wrap : A → Wrap A

go : Nat → Wrap Bool → Bool
go zero (wrap b) = b
go (suc n) (wrap true) = go n (transp (λ i → Wrap (Flip (loop i))) i0 (wrap true))
go (suc n) (wrap false) = go n (transp (λ i → Wrap (Flip (loop i))) i0 (wrap false))

test : go 16001 (wrap false) ≡ false
test = refl
