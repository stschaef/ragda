module AccPiPatternGroup where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

T : Bool → Set
T true  = Nat
T false = Bool

-- Two pattern binders sharing one type: each binds its own variable.
use : (((a , _) (_ , d) : Σ Nat (λ _ → Nat)) → T ((a + d) == 3)) → Nat
use f = f (1 , 10) (100 , 2)
