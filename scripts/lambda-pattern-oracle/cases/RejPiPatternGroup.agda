module RejPiPatternGroup where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

T : Bool → Set
T true  = Nat
T false = Bool

-- a = 1, d = 10: a + d is 11, so the result is a Bool.
use : (((a , _) (_ , d) : Σ Nat (λ _ → Nat)) → T ((a + d) == 3)) → Nat
use f = f (1 , 2) (100 , 10)
