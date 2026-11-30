module RejAbsurdThenLaterMeta where
open import Agda.Builtin.Nat
postulate f : Nat → Nat
data D : Nat → Set where
  c : D (f zero)
g : (n : Nat) → D (f (suc n)) → Nat
g n ()
h : Nat
h = _
