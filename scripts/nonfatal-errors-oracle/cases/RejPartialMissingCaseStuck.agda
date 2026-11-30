module RejPartialMissingCaseStuck where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
-- The definition is kept with its partial case tree: the covered case
-- reduces (p checks), the missing one is stuck (q is a hard error after the
-- warning, which names the rejection).
f : Bool → Bool
f true = false
p : f true ≡ false
p = refl
q : f false ≡ false
q = refl
