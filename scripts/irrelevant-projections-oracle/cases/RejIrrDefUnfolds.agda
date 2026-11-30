-- An irrelevant definition never unfolds (Reduce.hs dontUnfold).
module RejIrrDefUnfolds where
data ⊥ : Set where
.ack : Set → Set
ack x = x
id' : (X : Set) → X → X
id' X x = x
.t : ⊥ → ⊥
t b = id' (ack ⊥) b
