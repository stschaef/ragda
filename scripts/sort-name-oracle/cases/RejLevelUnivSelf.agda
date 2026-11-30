{-# OPTIONS --level-universe #-}
-- **Must-fail row.**  `LevelUniv : Set₁`, not `LevelUniv : LevelUniv`.
module RejLevelUnivSelf where

open import Agda.Primitive

bad : LevelUniv
bad = LevelUniv
