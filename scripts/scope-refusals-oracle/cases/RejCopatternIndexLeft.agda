module RejCopatternIndexLeft where
record Coind : Set₁ where
  coinductive
  field ind : Coind
open Coind
loop : Set → Coind
ind A loop = ind (loop A)
