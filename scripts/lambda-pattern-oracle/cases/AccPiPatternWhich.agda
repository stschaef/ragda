module AccPiPatternWhich where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

-- A pattern binder in a Pi telescope: `a` is the *first* component.
T : Bool → Set
T true  = Nat
T false = Bool

use : (((a , b) : Σ Nat (λ _ → Nat)) → T (a == 1)) → Nat
use f = f (1 , 2)
