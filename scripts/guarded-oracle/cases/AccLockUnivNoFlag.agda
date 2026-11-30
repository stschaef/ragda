-- primLockUniv needs no option (primLockUniv', Primitive.hs:684, has no
-- guard), and a Pi type whose domain is in LockUniv but carries no @tick is
-- an ordinary function type: funSort' (LockUniv, b) = b (Substitute.hs:1844).
module AccLockUnivNoFlag where

open import Agda.Builtin.Equality

primitive
  primLockUniv : Set₁

postulate
  Tick : primLockUniv
  A    : Set
  k    : Tick → A

f : Tick → Tick
f t = t

g : (Tick → A) → Tick → A
g h t = h (f t)

_ : g k ≡ k
_ = refl
