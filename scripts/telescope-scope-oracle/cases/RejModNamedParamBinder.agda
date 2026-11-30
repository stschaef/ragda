module RejModNamedParamBinder where

-- The label is B; the binder name X is not a name an argument can use.
open import Agda.Builtin.Nat

module Named {A : Set} {B = X : Set} where
  postulate H : X → A

open Named {A = Nat} {X = Nat}
