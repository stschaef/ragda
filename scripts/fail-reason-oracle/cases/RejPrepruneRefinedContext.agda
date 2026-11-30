-- tag: GeneralizationPrepruneErrorRefinedContext
-- Fail/Issue8161's shape with a different index: a generalised variable
-- depends on a meta made inside a pattern-lambda clause that refined the
-- context (Generalize.hs prePrune).
module RejPrepruneRefinedContext where

open import Agda.Builtin.Nat

data The {ℓ} (A : Set ℓ) : A → Set ℓ where
  yk : ∀ x → The A x

data Is1 : Nat → Set where
  yes : Is1 1

postulate
  same : {A : Set} {x : A} (it : The A x) → The (The A x) it → Set

case_of_ : ∀ {ℓ} {A : Set} {B : Set ℓ} → A → (A → B) → B
case x of f = f x

variable
  A : Set
  x : A
  it : The A x

postulate
  a : {n : Nat} (arg : Is1 n) → case arg of λ { yes → same _ it }
