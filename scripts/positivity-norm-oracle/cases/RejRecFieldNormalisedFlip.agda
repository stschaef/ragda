-- Twin of AccRecFieldNormalised: an inductive record whose field type only
-- shows the negative occurrence once `Flip` is unfolded.  A lost occurrence
-- here is a proof of ⊥.
module RejRecFieldNormalisedFlip where

data ⊥ : Set where

Flip : (Set → Set) → Set → Set
Flip F A = F A → A

record R : Set where
  inductive
  constructor mk
  field f : Flip (λ X → X) R → ⊥

bad : R → ⊥
bad (mk g) = g (mk g)

absurd : ⊥
absurd = bad (mk bad)
