module RejNoEtaViaModule where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record NE : Set where
  no-eta-equality
  field f : Nat

module M (r : NE) where
  open NE r
  -- No eta: r is not the record built from its own field.
  test : r ≡ record { f = f }
  test = refl
