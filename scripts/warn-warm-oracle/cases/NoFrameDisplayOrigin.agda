module NoFrameDisplayOrigin where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import WarmApplied

-- RewritesNothing under CheckClause.  The frame would print the clause's
-- type, which names M.P; agda prints it through the display form of the
-- copy N.P.  This port has no such form in a batch run, so the frame is not
-- printed, whether WarmApplied was checked or loaded.
t1 : ∀ x y → M.P (x + y)
t1 x y rewrite M.comm y x = M.p (x + y)
