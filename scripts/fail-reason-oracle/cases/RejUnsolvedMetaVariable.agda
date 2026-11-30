-- tag: UnsolvedMetaVariables
module RejUnsolvedMetaVariable where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

id : {A : Set} → A → A
id x = x

x : Nat
x = id _
