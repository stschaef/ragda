module RejDeclareClashUncaught where
open import ReflectCatchBase

f : Nat
unquoteDef f = declNat f 4
