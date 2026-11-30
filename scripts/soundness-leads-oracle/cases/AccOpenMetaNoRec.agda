{-# OPTIONS --allow-unsolved-metas #-}
-- An open meta in a block with no other recursion: agda leaves it open and
-- accepts; it must not make `test` a cyclic SCC here (Succeed/Issue1009).
module AccOpenMetaNoRec where
open import Agda.Builtin.Nat
test : Nat → Nat
test n = _
