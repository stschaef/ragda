{-# OPTIONS --allow-unsolved-metas #-}
-- An open type meta and its sort meta.
module Lib where

postulate
  B : _

id' : {A : Set} → A → A
id' x = x
