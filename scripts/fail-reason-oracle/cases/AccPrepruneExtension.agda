-- RejPrepruneRefinedContext's twin without the refining pattern lambda: the
-- meta is made in a simple extension of the generalisation's context, so
-- prePrune does not object, and agda accepts (the meta is generalised over).
module AccPrepruneExtension where

open import Agda.Builtin.Nat

data The {ℓ} (A : Set ℓ) : A → Set ℓ where
  yk : ∀ x → The A x

postulate
  same : {A : Set} {x : A} (it : The A x) → The (The A x) it → Set

variable
  A : Set
  x : A
  it : The A x

postulate
  a : {n : Nat} → same _ it
