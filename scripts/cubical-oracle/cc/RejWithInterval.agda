{-# OPTIONS --cubical #-}
-- Matching i0/i1 on an interval variable is still NotADatatype
-- (Rules/LHS.hs:1681 isInterval), even though checkInternal now accepts the
-- constructor terms i0/i1 (see AccWithTransp).  Splitting I like a Bool
-- would let `g` tell the endpoints apart along a path.
module RejWithInterval where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Bool

g : I → Bool
g i0 = true
g i1 = false
g _  = true
