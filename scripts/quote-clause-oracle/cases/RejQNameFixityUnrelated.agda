-- Twin of AccQNameFixity: a name without a fixity declaration is unrelated.
module RejQNameFixityUnrelated where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Float
open import Agda.Builtin.Reflection

plain : Nat
plain = 0

_ : primQNameFixity (quote plain) ≡ fixity non-assoc (related 20.0)
_ = refl
