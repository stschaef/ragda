module AccModulePatternWhich where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

T : Bool → Set
T true  = Nat
T false = Bool

-- A pattern binder in a module telescope (ccl Cubical.Algebra.AbGroup.Base):
-- one parameter, its components let-bound for the module body.
module M ((a , b) : Σ Nat (λ _ → Nat)) where
  pick : Nat
  pick = a

-- An anonymous module, as in ccl, and a later binder that mentions a
-- component.
module _ ((a , b) : Σ Nat (λ _ → Nat)) (v : T (b == 2)) where
  other : Nat
  other = b

check : T (M.pick (1 , 2) == 1)
check = 0

check₂ : T (other (5 , 2) 7 == 2)
check₂ = 0
