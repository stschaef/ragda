{-# OPTIONS --no-copatterns #-}
module AccNoCopatternsPlain where
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
record R : Set where
  field fld : Bool
open R
r : Bool → R
r b = record { fld = b }
not : Bool → Bool
not true = false
not false = true
ok : fld (r (not true)) ≡ false
ok = refl
