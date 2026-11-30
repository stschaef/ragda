{-# OPTIONS --no-load-primitives #-}
-- The sorts a module binds are the importer's too (stImportedBuiltins),
-- including the suffixed spelling Type₁ (canHaveSuffixTest).
module AccNlpImport where

open import AccNlpBasic

data Unit : Type where
  tt : Unit

big1 : Type₁
big1 = Type

lem : id tt ≡ tt
lem = refl
