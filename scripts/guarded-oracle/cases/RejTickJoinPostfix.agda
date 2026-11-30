{-# OPTIONS --guarded #-}
-- A tick used twice through a postfix projection.
module RejTickJoinPostfix where

open import LibTick

bad : {A : Set} → ▹ R A → ▹ A
bad x t = x t .fld t
