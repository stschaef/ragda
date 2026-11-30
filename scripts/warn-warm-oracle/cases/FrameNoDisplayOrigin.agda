module FrameNoDisplayOrigin where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import WarmPlain

-- The twin: no module application, so M.P prints as it is, cold and warm.
t1 : ∀ x y → M.P (x + y)
t1 x y rewrite M.comm y x = M.p (x + y)
