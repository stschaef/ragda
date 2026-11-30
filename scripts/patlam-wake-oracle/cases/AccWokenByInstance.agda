module AccWokenByInstance where

data Q : Set where
  a : Q

data O : Set where
  a : O

record Def (T : Set) : Set where
  field d : T

instance
  dq : Def Q
  dq = record { d = Q.a }

record ⊤ : Set where

use : {T : Set} {{_ : Def T}} → (T → T) → ⊤
use f = record {}

g : ⊤
g = use (λ { a → a })
