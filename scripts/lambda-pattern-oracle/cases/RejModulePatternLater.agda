module RejModulePatternLater where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

T : Bool → Set
T true  = Nat
T false = Bool

-- The later binder's type sees `b`, the second component: with (5 , 3) it
-- is T false = Bool, and 7 is not a Bool.
module _ ((a , b) : Σ Nat (λ _ → Nat)) (v : T (b == 2)) where
  other : Nat
  other = b

check₂ : Nat
check₂ = other (5 , 3) 7
