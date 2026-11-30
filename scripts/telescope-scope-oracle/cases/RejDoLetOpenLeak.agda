module RejDoLetOpenLeak where

open import Agda.Builtin.Nat

record Id (A : Set) : Set where
  constructor box
  field unbox : A
open Id

_>>=_ : {A B : Set} → Id A → (A → Id B) → Id B
box a >>= f = f a

return : {A : Set} → A → Id A
return = box

module M (n : Nat) where
  k : Nat
  k = n

t : Id Nat
t = do
  x ← return 1
  let open M x
  return k

-- k came from a `let open` inside the do block.
u : Nat
u = k
