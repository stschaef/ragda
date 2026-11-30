{-# OPTIONS --auto-inline #-}
-- `m : ⟨ x ⟩` elaborates to `_inst .⟨_⟩ x`, a type headed by a meta (solved
-- by the time `m`'s clause is checked).  Upstream's `isAlias` looks at the
-- stored type without instantiating it, so `m` is checked by `checkAlias`,
-- which never runs `autoInline`: `f`'s body stays a call of `m`.
module AccAliasMetaHeadNotInlined where

open import AliasInlineBase

f : Nat → Nat → Nat
f x y = m
  where
  m : ⟨ x ⟩
  m = g x

test : headIs f g ≡ false
test = refl
