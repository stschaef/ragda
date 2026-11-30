module RejShortCatchall where

-- The sibling of AccShortCatchall: `f false true` is the second clause's `x`,
-- i.e. `false`, not `true`.  An expansion that substituted the split
-- constructor for the clause's last existing variable, or let the third
-- clause win, would accept this.

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

f : Bool → Bool → Bool
f x false = true
f x = λ _ → x
f x true = true

ok : f false true ≡ true
ok = refl
