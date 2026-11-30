module RejRewriteMetaEqn where

open import RMBase

-- test/interaction/Issue1110b with `_` for the hole: the equation is
-- `?0 ≡ zero`, so the isReflexive test compares a meta with zero under
-- dontAssignMetas.  agda: the rewrite does nothing, P x ≠ P zero is not
-- reached because the meta stays unsolved.  ragda used to loop here.
f : ∀ x → P x
f x rewrite bla _ = p
