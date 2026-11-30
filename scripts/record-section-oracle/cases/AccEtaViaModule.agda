module AccEtaViaModule where

open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

record E : Set where
  field f : Nat

module M (r : E) where
  open E r
  -- Eta: r is the record built from its own field.
  test : r ≡ record { f = f }
  test = refl
