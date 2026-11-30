module RejModulePatternWhich where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

T : Bool → Set
T true  = Nat
T false = Bool

-- `a` is the first component: M.pick (1 , 2) is 1, so T (… == 2) is Bool.
module M ((a , b) : Σ Nat (λ _ → Nat)) where
  pick : Nat
  pick = a

check : T (M.pick (1 , 2) == 2)
check = 0
