{-# OPTIONS --allow-unsolved-metas #-}
-- The instance meta's *type* `C _y` mentions an ordinary meta.  agda's only
-- candidate `A′.i : C (f x)` solves `_y := f x`, and the call is a loop.
module RejOpenMetaInstanceElsewhere where
open import Agda.Builtin.Bool
open import RejOpenInstanceLoopLib.C
it : {y : Bool} → ⦃ C y ⦄ → C y
it ⦃ z ⦄ = z
f : Bool → Bool
f x = c (it {y = _})
  where open import RejOpenInstanceLoopLib.CInst {b = f x} as A′
