{-# OPTIONS --cubical #-}
-- As AccPathMetaFun, but the meta is declared a loop at `F`, while its
-- applications force it to be `h`, which ends at `G`.
module RejPathMetaFun where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

postulate
  A : Set
  F G : Bool → A
  h : F ≡ G
  P : A → Set
  u : (i : I) (n : Bool) → P (h i n)

f : {q : F ≡ F} → ((i : I) (n : Bool) → P (q i n)) → A
f _ = F true

test : A
test = f u
