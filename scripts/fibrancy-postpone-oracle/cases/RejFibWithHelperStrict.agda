{-# OPTIONS --cubical #-}
module RejFibWithHelperStrict where

-- AccFibWithHelperMeta's twin: `helper`'s type meta is solved to a strict
-- type, so the postponed with-split on the fibrant `Dec` must fail.
open import Agda.Builtin.Nat

data Dec : Set where
  yes no : Dec

dec : Nat → Dec
dec zero = yes
dec (suc _) = no

data S : SSet where
  s₁ s₂ : S

f : Nat → S
f n = helper
  where
  helper : _
  helper with dec n
  ... | yes = s₁
  ... | no  = s₂
