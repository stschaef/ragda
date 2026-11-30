-- patternBindingForcedVars (Unify.hs:972), Succeed/Issue1075's shape.
-- The first clause makes the coverage checker split `V t` while `t` is still
-- a variable.  Its `vp` case solves `t := pair x y` with `x`, `y` forced
-- arguments of `vp`; patternBindingForcedVars makes that solution the lazy
-- constructor pattern `pair x y` binding them, so the second clause's
-- user-written `pair x y` matches the case.  Were `t` a dot pattern there,
-- the second clause would not match and the case would be reported missing.
module AccForcedPatternBinding where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data T : Set where
  a    : T
  pair : T → T → T

data V : T → Set where
  va : V a
  vp : {x y : T} → V x → V y → V (pair x y)

left : (t : T) → V t → T
left t va = a
left (pair x y) (vp v w) = x

check : left (pair a (pair a a)) (vp va (vp va va)) ≡ a
check = refl
