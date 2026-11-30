-- Twin of AccPrimInjective: the hypothesis is `primCharToNat 'a' ≡
-- primCharToNat 'b'`, i.e. `97 ≡ 98`, which `refl` does not prove.
module RejPrimInjectiveDistinct where

open import Agda.Builtin.Equality
open import Agda.Builtin.Char
open import Agda.Builtin.Char.Properties

bad : 'a' ≡ 'b'
bad = primCharToNatInjective 'a' 'b' refl
