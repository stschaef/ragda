{-# OPTIONS --safe --cubical --no-import-sorts --guardedness #-}
module TyE where
open import Agda.Primitive.Cubical public
open import Agda.Primitive public
  using    ( Level
           ; SSet )
  renaming ( lzero to ℓ-zero
           ; Set   to Type
           ; Setω  to Typeω )

X : Type₁
X = Type
