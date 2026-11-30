-- An instance argument of a singleton record type is solved by
-- `etaExpandMetaSafe`, but its `FindInstance` still runs and finds no
-- candidate: `[InstanceNoCandidate]`.
module RejInstEtaNoCandidate where

record Unit : Set where
  constructor tt

record Cls (A : Set) : Set where
  constructor mk
  field
    u : Unit

need : ∀ {A : Set} ⦃ _ : Cls A ⦄ → Set
need {A} = A

data Bool : Set where
  true false : Bool

x : Set
x = need {Bool}
