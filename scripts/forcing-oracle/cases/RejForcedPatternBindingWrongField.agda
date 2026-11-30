-- AccForcedPatternBinding's must-fail twin: the pattern the forced
-- variables are bound in is `pair x y`, so `left` returns the FIRST
-- component.  A binding that confused the two forced variables would accept
-- the second.
module RejForcedPatternBindingWrongField where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data T : Set where
  a    : T
  b    : T
  pair : T → T → T

data V : T → Set where
  va : V a
  vb : V b
  vp : {x y : T} → V x → V y → V (pair x y)

left : (t : T) → V t → T
left (pair x y) (vp v w) = x
left .a va = a
left .b vb = b

check : left (pair a b) (vp va vb) ≡ b
check = refl
