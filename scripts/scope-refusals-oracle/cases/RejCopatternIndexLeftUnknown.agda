module RejCopatternIndexLeftUnknown where
record Coind : Set₁ where
  field ind : Set
loop : Set → Coind
Coind.ind A loop = A
