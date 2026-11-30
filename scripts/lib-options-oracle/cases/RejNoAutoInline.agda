-- AccAutoInline without --auto-inline: case_of_ is not unfolded, so plus
-- does not pass the termination checker.
module RejNoAutoInline where
data Nat : Set where
  zero : Nat
  suc  : Nat → Nat
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
plus : Nat → Nat → Nat
plus m n = case m of λ { zero → n ; (suc m') → suc (plus m' n) }
