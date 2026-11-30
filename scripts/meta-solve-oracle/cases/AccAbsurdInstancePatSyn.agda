-- Issue #7176: an absurd pattern in instance position becomes, on the
-- right-hand side, an *instance* meta (`patternToExpr`, `newValueMetaOfKind`),
-- solved here by the instance argument `c` brought into scope.
module AccAbsurdInstancePatSyn where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data D : Set where
  c : {{ i : 0 ≡ 1 }} → D

pattern ff = c {{ () }}

works : D → D
works ff

issue7176 : D → D
issue7176 c = ff
