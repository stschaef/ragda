module RejDataFitsThenErrorSameDecl where
open import Agda.Builtin.Nat
-- The hard error is in the same declaration as the warning: the declaration
-- is undone, the warning is kept and printed first.
data D : Set where
  c : Set → D
  d : zero → D
