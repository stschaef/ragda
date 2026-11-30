-- An irrelevant argument is still type checked: tt : ⊤ is not a ⊥.
module RejIrrArgIllTyped where
data ⊥ : Set where
record ⊤ : Set where
  constructor tt
f : .⊥ → ⊤
f _ = tt
g : ⊤
g = f tt
