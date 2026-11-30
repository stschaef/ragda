-- `with … in` generalises over the `refl` that becomes ill-typed after
-- abstracting the with-expression, and only that one (Abstract.hs:80, the
-- type-based abstractType of `refl w`; test/Succeed/Issue8312).  Needs
-- noConstraints to ignore the non-blocking level constraint on the frozen
-- `_≡_` level meta (Constraints.hs:174).  Also `with p ← e in eq`
-- (invertEqnRHS, Rules/Def.hs:940).
module RejWithInReflSet where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

data ⊤ : Set where
  tt : ⊤

postulate u : ⊤

f : Set
f with u in e
f | tt = Nat

f' : _≡_ {A = u ≡ u} refl refl → f ≡ ⊤
f' _ with u in e
f' _ | tt = refl

record Pair : Set where
  constructor _,_
  field fst snd : Nat

swap : Pair → Pair
swap (a , b) = b , a

g : (p : Pair) → Nat
g p with (a , b) ← swap p in eq = a

test : g (1 , 2) ≡ 2
test = refl

g-eq : (p : Pair) → swap (swap p) ≡ p
g-eq p with (a , b) ← p in eq = refl
