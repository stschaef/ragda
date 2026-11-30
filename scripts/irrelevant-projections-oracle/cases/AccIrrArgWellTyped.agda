-- A well-typed irrelevant argument, and an irrelevant definition used irrelevantly.
module AccIrrArgWellTyped where
record ⊤ : Set where
  constructor tt
.k : ⊤
k = tt
f : .⊤ → ⊤
f _ = tt
g : ⊤
g = f k
