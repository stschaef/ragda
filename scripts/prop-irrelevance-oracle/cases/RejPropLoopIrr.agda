{-# OPTIONS --prop #-}
module RejPropLoopIrr where

open import Agda.Builtin.Nat

postulate P : Prop

loop : .(n : Nat) → P
loop n = loop (suc n)
