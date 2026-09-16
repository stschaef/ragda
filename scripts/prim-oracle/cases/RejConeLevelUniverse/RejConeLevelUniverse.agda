{-# OPTIONS --level-universe #-}
module RejConeLevelUniverse where

-- `--level-universe` is coinfective (`infectiveCoinfectiveOptions`,
-- Base.hs:976): every import of a `--level-universe` module must carry it
-- too.  `Agda.Primitive` does; `LevelUnivLib` does not.  The implicit import
-- must not have disarmed `checkOptionsCompatible` for the explicit one.
open import LevelUnivLib

open Agda.Primitive
