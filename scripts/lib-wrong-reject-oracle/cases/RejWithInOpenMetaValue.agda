-- Twin of AccWithInOpenMeta: the open return-type meta is solved by the
-- with-clause, and the value is wrong (`g (1 , 2)` is 2).
module RejWithInOpenMetaValue where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

record Pair : Set where
  constructor _,_
  field fst snd : Nat

swap : Pair → Pair
swap (a , b) = b , a

g : Pair → _
g p with (a , b) ← swap p in eq = a

check : g (1 , 2) ≡ 1
check = refl
