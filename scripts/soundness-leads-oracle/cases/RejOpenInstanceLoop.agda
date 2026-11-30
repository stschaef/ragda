{-# OPTIONS --allow-unsolved-metas #-}
-- agda solves the instance to `A′.i`, i.e. `f x`, and reports the loop
-- [TerminationIssue]; a port that leaves the instance meta open must not
-- drop the call hidden in it.
module RejOpenInstanceLoop where
open import Agda.Builtin.Bool
it : ⦃ Bool ⦄ → Bool
it ⦃ b ⦄ = b
f : Bool → Bool
f x = it where open import RejOpenInstanceLoopLib.Import {b = f x} as A′
