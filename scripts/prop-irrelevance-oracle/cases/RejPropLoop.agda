{-# OPTIONS --prop #-}
-- The body of a Prop-valued function is wrapped in DontCare; the
-- termination checker still looks under it (TermCheck.hs:1217).
module RejPropLoop where

open import Agda.Builtin.Nat

postulate P : Prop

loop : Nat → P
loop n = loop (suc n)
