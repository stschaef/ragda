{-# OPTIONS --cubical #-}
-- A binder after the path dimension: the endpoints are functions, and
-- `fullBoundary` applies them (`_q @ i n = h @ i n`).
module AccPathMetaFun where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

postulate
  A : Set
  F G : Bool → A
  h : F ≡ G
  P : A → Set
  u : (i : I) (n : Bool) → P (h i n)

f : {g k : Bool → A} {q : g ≡ k} → ((i : I) (n : Bool) → P (q i n)) → Bool → A
f {g = g} _ n = g n

test : (n : Bool) → f u n ≡ F n
test n _ = F n
