module RejBlockNeverSolved where
open import BlockTCLib
-- Nothing ever solves the hole's type: an unsolved UnquoteTactic constraint.
t : Set₁
t = Set
  where
  u : _
  u = byNat
