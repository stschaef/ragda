{-# OPTIONS --allow-unsolved-metas #-}
module AccOpenMetaHoleNoRec where
open import Agda.Builtin.Nat
f : Nat → Nat
f zero = ?
f (suc n) = 0
g : Nat → Nat
g n = f n
