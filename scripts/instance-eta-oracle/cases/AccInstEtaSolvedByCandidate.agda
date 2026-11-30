-- The eta-expanded instance meta is compared, not assigned, with the unique
-- candidate's solution (`equalTerm t (MetaV m …) v`).
module AccInstEtaSolvedByCandidate where

record Unit : Set where
  constructor tt

record Cls (A : Set) : Set where
  constructor mk
  field
    u : Unit

data Bool : Set where
  true false : Bool

instance
  ClsBool : Cls Bool
  ClsBool = mk tt

need : ∀ {A : Set} ⦃ _ : Cls A ⦄ → Set
need {A} = A

x : Set
x = need {Bool}
