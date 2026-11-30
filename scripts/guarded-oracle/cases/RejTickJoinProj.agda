{-# OPTIONS --guarded #-}
-- A tick used twice through a record projection (prefix form).
module RejTickJoinProj where

open import LibTick

bad : {A : Set} → ▹ R A → ▹ A
bad x t = fld (x t) t
