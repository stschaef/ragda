-- `5 =?= 5 : Nat` under --without-K.  literalStrategy's Deletion is refused,
-- but tryUnifyStep falls through to dataStrategy, whose eqConstructorForm
-- turns 5 into `suc 4`; Injectivity at the index-free Nat then peels one
-- `suc` per round down to `zero =?= zero`.  No K, so agda 2.9.0 accepts.
{-# OPTIONS --without-K #-}
module AccWithoutKNatLit where

open import Agda.Builtin.Nat

data P : Nat -> Set where
  p : P 5

g : P 5 -> Set₁
g p = Set
