-- FROMNAT bound in an imported module: `7 : Small` is `fromNat 7 {{tt}}`,
-- whose Constraint `IsTrue (7 < 10)` reduces to ⊤ and is found by instance
-- search.  Also checks the elaborated value by refl.
module AccConstraintHolds where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import LitOv.Number

seven : Small
seven = 7

thm : seven ≡ mk 7
thm = refl

n : Nat
n = 12
