{-# OPTIONS --rewriting #-}
module PostRwH where

open import Agda.Builtin.Equality public
open import Agda.Builtin.Equality.Rewrite public

postulate
  N   : Set
  z s : N
  f   : N → N
