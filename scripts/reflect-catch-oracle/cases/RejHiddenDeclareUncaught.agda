module RejHiddenDeclareUncaught where
open import ReflectCatchBase

hArg : ∀ {a} {A : Set a} → A → Arg A
hArg = arg (arg-info hidden (modality relevant quantity-ω))

unquoteDecl g = declareDef (hArg g) (def (quote Nat) []) >> defNat g 2
