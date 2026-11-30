module AccHiddenDeclareCaught where
open import ReflectCatchBase

hArg : ∀ {a} {A : Set a} → A → Arg A
hArg = arg (arg-info hidden (modality relevant quantity-ω))

-- declareDef of a hidden name is `unquoteError`, a TypeError
-- (Unquote.hs:997): catchTC catches it.
unquoteDecl g = catchTC (declareDef (hArg g) (def (quote Nat) [])) (declNat g 2)

_ : g ≡ 2
_ = refl
