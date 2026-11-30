-- `with … in eq` whose goal still has an open meta when piAbstract runs
-- (Abstract.hs:80): the meta in the signature is solved by the clause.
-- stdlib Data.Fin.Properties combine-surjective (`∃₂ λ j k → combine j k ≡
-- i`, whose implicit arguments to `combine` are solved by the body) refused
-- with "with-abstraction left a `hole` behind": the leftover check read the
-- open meta as mentioning every name.
module AccWithInOpenMeta where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

postulate
  f : Nat → Nat
  P : Nat → Set
  p : ∀ {n} → P n

test : Nat → P _
test x with f x in eq
... | y = p {zero}

record Pair : Set where
  constructor _,_
  field fst snd : Nat

swap : Pair → Pair
swap (a , b) = b , a

g : Pair → _
g p with (a , b) ← swap p in eq = a

check : g (1 , 2) ≡ 2
check = refl

h : (p : Pair) → Pair.fst (swap p) ≡ _
h p with (a , b) ← swap p in eq = refl

h-check : h (1 , 2) ≡ refl {x = 2}
h-check = refl
