{-# OPTIONS --rewriting #-}
-- The flag alone, with the builtin relation bound and no rule: nothing changes.
module AccFlagNoRules where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.Nat
t : 2 + 2 ≡ 4
t = refl
u : primRewriteNoMatch 3 ≡ 3
u = refl
