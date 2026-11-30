-- test/Fail/Issue2580's shape: the only match on the hidden argument is an
-- absurd pattern, which makes it Invariant.
module RejAbsurdWrittenHidden where
open import AbsBase

abort : (k : Nat) (A : Set) {_ : ⊥} → A
abort k A {}

test : (x y : ⊥) → abort 0 Bool {x} ≡ abort 1 Bool {y}
test x y = refl
