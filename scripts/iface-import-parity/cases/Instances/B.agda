module B where
open import Agda.Builtin.Nat public using (Nat; zero; suc)
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public

record Eq (A : Set) : Set where
  field
    _==_ : A → A → Bool
open Eq {{...}} public

instance
  eqNat : Eq Nat
  eqNat = record { _==_ = N._==_ }

  eqBool : Eq Bool
  eqBool = record { _==_ = eqB }
    where
      eqB : Bool → Bool → Bool
      eqB true  true  = true
      eqB false false = true
      eqB _     _     = false
