-- Twin of AccRecPatNotMatch with a *data* pair: a data constructor pattern
-- is a proper match, so `h`'s second argument is `Mixed`.
module RejDataPatMatch where

open import Agda.Builtin.Nat

data _×_ (A B : Set₁) : Set₁ where
  _,_ : A → B → A × B

h : Nat → Set × Set → Set
h zero    (A , B) = A
h (suc n) (A , B) = B

data D (n : Nat) : Set where
  c : h n (D n , D n) → D n
