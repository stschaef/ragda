-- Twin of AccPrimInjective: the primitive states injectivity, not its
-- converse; its type is `f t ≡ f u → t ≡ u`.
module RejPrimInjectiveDirection where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Word
open import Agda.Builtin.Word.Properties

wrong : (a b : Word64) → a ≡ b → primWord64ToNat a ≡ primWord64ToNat b
wrong = primWord64ToNatInjective
