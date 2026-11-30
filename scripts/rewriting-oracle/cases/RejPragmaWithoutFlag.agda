-- NeedOptionRewriting's shape: without --rewriting the pragma is a
-- UselessPragma warning and the rule never fires, so refl fails.
module RejPragmaWithoutFlag where
open import Agda.Builtin.Equality
data N : Set where
  z : N
  s : N → N
_+_ : N → N → N
z + n = n
s m + n = s (m + n)
{-# BUILTIN REWRITE _≡_ #-}
postulate plus0 : ∀ {x} → (x + z) ≡ x
{-# REWRITE plus0 #-}
t : ∀ {x} → (x + z) ≡ x
t = refl
