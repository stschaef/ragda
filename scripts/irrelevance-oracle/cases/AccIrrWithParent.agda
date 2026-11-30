-- An irrelevant definition with a `with`: the with-function's clauses are
-- checked at the parent's modality (Rules/Def.hs:1267), so its body may use
-- an irrelevant definition.
module AccIrrWithParent where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

postulate
  .a : Nat

.w : Bool → Nat
w x with x
... | true = a
... | false = zero
