{-# OPTIONS --allow-unsolved-metas #-}
-- Succeed/Issue1111: rewriting with an equation whose implicit arguments are
-- holes.  The LHS unifier's Solution step asks usableMod about a term headed
-- by an open meta; upstream's MetaV arm (Irrelevance.hs:258) answers True
-- from the meta's own modality before it would block on the meta.
module AccUsableModMetaArm where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

postulate comm : ∀ {n m} → n + m ≡ m + n

test : ∀ {x y} → x + (x + y) ≡ x + (y + x)
test {x} {y} rewrite comm {n = {!!}} {m = {!!}} = {!!}
