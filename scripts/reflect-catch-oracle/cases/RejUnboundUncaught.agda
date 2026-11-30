module RejUnboundUncaught where
open import ReflectCatchBase

unquoteDecl g = getType g >> declNat g 4
