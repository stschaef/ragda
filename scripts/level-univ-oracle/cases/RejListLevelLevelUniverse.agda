{-# OPTIONS --level-universe #-}
module RejListLevelLevelUniverse where

open import Agda.Primitive
open import Agda.Builtin.List

T : Set
T = List Level
