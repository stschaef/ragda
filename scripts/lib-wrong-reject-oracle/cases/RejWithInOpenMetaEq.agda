-- Twin of AccWithInOpenMeta: the open meta in `h`'s type is solved by the
-- with-clause's `refl` to `Pair.fst (swap p)`, which is 2 at `(1 , 2)`.
module RejWithInOpenMetaEq where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

record Pair : Set where
  constructor _,_
  field fst snd : Nat

swap : Pair → Pair
swap (a , b) = b , a

h : (p : Pair) → Pair.fst (swap p) ≡ _
h p with (a , b) ← swap p in eq = refl

h-check : h (1 , 2) ≡ refl {x = 1}
h-check = refl
