module ReflectCatchBase where

open import Agda.Builtin.Nat public
open import Agda.Builtin.Unit public
open import Agda.Builtin.List public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Reflection public

infixl 1 _>>=_ _>>_
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC

_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
m >> k = m >>= λ _ → k

vArg : ∀ {a} {A : Set a} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

-- Define `f` as the constant n.
defNat : Name → Nat → TC ⊤
defNat f n = defineFun f (clause [] [] (lit (nat n)) ∷ [])

-- Declare `f : Nat` and define it as n.
declNat : Name → Nat → TC ⊤
declNat f n = declareDef (vArg f) (def (quote Nat) []) >> defNat f n
