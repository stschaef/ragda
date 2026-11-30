-- `let p = e` / `λ (p) → …` with a record pattern binds *every* variable of
-- the pattern telescope (checkLetBinding' LetPatBind, Rules/Term.hs:2083),
-- including an unnamed instance field, which is then an instance candidate.
-- ragda skipped unnamed slots (stdlib Data.Nat.Primality prime?,
-- [InstanceNoCandidate]).
module AccLetPatInstanceField where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

record NT (n : Nat) : Set where
  field nt : T (1 < n)

postulate
  D : Nat → Set
  recompute : ∀ {n} → .{{NT n}} → NT n

record Div (n : Nat) : Set where
  constructor div
  field
    {d}    : Nat
    .{{p}} : NT d
    dd     : D d

-- clause pattern: the irrelevant instance field is an instance in scope

-- pattern lambda
v2 : ∀ {n} → (∀ {d} → NT d → D d → ⊤) → Div n → ⊤
v2 k = λ (div x) → k recompute x
