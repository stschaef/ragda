module AccUnboundGetType where
open import ReflectCatchBase

-- `g` is not in the signature yet: getType raises Unquote.UnboundName,
-- which catchTC catches.
unquoteDecl g = catchTC (getType g >> declNat g 4) (declNat g 3)

_ : g ≡ 3
_ = refl

-- getDefinition likewise.
unquoteDecl h = catchTC (getDefinition h >> declNat h 4) (declNat h 3)

_ : h ≡ 3
_ = refl

-- A bound name: getType succeeds.
unquoteDecl k = catchTC (getType (quote g) >> declNat k 4) (declNat k 3)

_ : k ≡ 4
_ = refl
