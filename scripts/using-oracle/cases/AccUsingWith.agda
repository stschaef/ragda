module AccUsingWith where

open import UsingBase

-- `using` before a `with`, a `rewrite` and a `where` (Succeed/WithLeftLet's
-- shapes, with the values pinned by refl).  The with-function inherits the
-- let-bindings (Rules/Def.hs:724 installInheritedLets).
f : Nat × Nat → Bool → Nat
f p b using x , y ← p with b
... | true  = x
... | false = y

f₁ : f (3 , 5) true ≡ 3
f₁ = refl

f₂ : f (3 , 5) false ≡ 5
f₂ = refl

g : (n : Nat) → (∀ m → m + 0 ≡ m) → (n + n) + 0 ≡ n + n
g n eq using d ← n + n rewrite eq d = refl

h : Nat × Nat → Nat
h p using x , y ← p = z
  where
  z : Nat
  z with x + y
  ... | s = s * x

h-ok : h (2 , 3) ≡ 10
h-ok = refl

-- Under a with-clause.
k : Nat × Nat → Bool → Nat
k p b with b
... | true using x , y ← p = x
... | false using x , y ← p = y

k-ok : k (3 , 5) false ≡ 5
k-ok = refl
