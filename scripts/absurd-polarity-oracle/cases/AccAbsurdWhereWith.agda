-- 1lab Data.List.Membership's shape: a `where` function with a `with` over a
-- view; the with-function's case `n = zero` is a generated absurd clause.  The
-- module parameter `k` is unused, so Nonvariant, and `refl` relates the two
-- instances of the module.
module AccAbsurdWhereWith where
open import AbsBase

data FView : {n : Nat} → Fin n → Set where
  zero : ∀ {n} → FView {suc n} fz
  suc  : ∀ {n} (i : Fin n) → FView (fs i)

fview : ∀ {n} (i : Fin n) → FView i
fview fz     = zero
fview (fs i) = suc i

f : {k : Nat} (n : Nat) → Fin n → Nat
f {k = k} = λ n i → go n i module M where
  go : (n : Nat) → Fin n → Nat
  go n i with fview i
  go (suc n) _ | zero  = 0
  go (suc n) _ | suc j = suc (go n j)

test : (k k' n : Nat) (i : Fin n) → M.go {k = k} n i ≡ M.go {k = k'} n i
test k k' n i = refl
