{-# OPTIONS --level-universe #-}
module AccPrimLevelUniverse where

-- `--level-universe` is coinfective; `Agda.Primitive` carries it.
open Agda.Primitive

postulate A : LevelUniv
