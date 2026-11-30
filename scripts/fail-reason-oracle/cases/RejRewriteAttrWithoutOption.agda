module RejRewriteAttrWithoutOption where
-- tag: AttributeKindNotEnabled

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

module _ (f : Nat → Nat) (@rewrite p : f 0 ≡ 1) where
