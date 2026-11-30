{-# OPTIONS --cubical #-}
-- A long closed evaluation in constant space, one transport at a data type
-- with a parameter per step (the accumulator is forced at every step, and
-- 16000 flips of `false` are `false`).  Each such transport goes under the
-- family's binder, which extends long-lived state (a context cell, a
-- checkpoint); the reduction machine's collector used to pin everything
-- allocated before such a change, so nothing was collected and the run
-- refused at the live-heap budget (exit 86, 361 MB) where agda accepts.
-- Now 75 MB.  (The grammars library's Theory.Instances.Bags.Quicksort.Tests.)
module AccGcDataTranspLoop where
open import GcBase
open import Agda.Builtin.Nat

data Wrap (A : Set) : Set where
  wrap : A → Wrap A

go : Nat → Wrap Bool → Bool
go zero (wrap b) = b
go (suc n) (wrap true) = go n (transp (λ i → Wrap (Flip (loop i))) i0 (wrap true))
go (suc n) (wrap false) = go n (transp (λ i → Wrap (Flip (loop i))) i0 (wrap false))

test : go 16000 (wrap false) ≡ false
test = refl
