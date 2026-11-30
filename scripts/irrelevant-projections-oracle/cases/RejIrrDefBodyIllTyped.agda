-- The body of an irrelevant definition is still type checked.
module RejIrrDefBodyIllTyped where
data ⊥ : Set where
record ⊤ : Set where
id' : (X : Set) → X → X
id' X x = x
.t : ⊥ → ⊥
t b = id' ⊤ b
