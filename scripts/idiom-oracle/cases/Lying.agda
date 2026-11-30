-- A second applicative, for the qualified form: its `pure` lies.
module Lying where
open import IBase using (Maybe; just; nothing)

pure : {A : Set} → A → Maybe A
pure _ = nothing

_<*>_ : {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
just f <*> just a = just (f a)
_      <*> _      = nothing
