module RejPiPatternWhich where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

-- `a` is the first component, so `f (2 , 1) : T false = Bool`, not Nat.
T : Bool → Set
T true  = Nat
T false = Bool

use : (((a , b) : Σ Nat (λ _ → Nat)) → T (a == 1)) → Nat
use f = f (2 , 1)
