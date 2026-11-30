-- Twin of AccPrimInjective: with a variable proof the primitive is stuck
-- (it fires only on a constructor, Primitive.hs:474), so it is not `refl`.
module RejPrimInjectiveStuck where

open import Agda.Builtin.Equality
open import Agda.Builtin.Char
open import Agda.Builtin.Char.Properties

stuck : (c : Char) (p : primCharToNat c ≡ primCharToNat c) →
        primCharToNatInjective c c p ≡ refl
stuck c p = refl
