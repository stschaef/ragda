-- Two distinct instances of the field type are in scope, so the instance
-- meta made from `{{ () }}` is ambiguous and agda rejects; picking either
-- would decide `pick x y` and make the `refl` below go through.
module RejAbsurdInstancePatSynAmbiguous where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data D : Set where
  c : {{ b : Bool }} → D

pattern ff = c {{ () }}

get : D → Bool
get (c {{ b }}) = b

pick : Bool → Bool → D
pick x y = let instance i = x; j = y in ff

wrong : get (pick true false) ≡ true
wrong = refl
