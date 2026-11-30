{-# OPTIONS --level-universe #-}
-- `LevelUniv : Set₁` (`univSort LevelUniv = Type 1`) and `Level : LevelUniv`.
module AccLevelUnivType where

open import Agda.Primitive

L : Set₁
L = LevelUniv

Lv : LevelUniv
Lv = Level
