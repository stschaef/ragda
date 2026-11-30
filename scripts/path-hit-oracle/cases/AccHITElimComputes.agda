{-# OPTIONS --cubical #-}
module AccHITElimComputes where
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_; primIMin to _∧_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} _ = x

data S¹ : Set where
  base : S¹
  loop : base ≡ base

id' : S¹ → S¹
id' base = base
id' (loop i) = loop i

flip : S¹ → S¹
flip base = base
flip (loop i) = loop (~ i)

t1 : id' base ≡ base
t1 = refl

t2 : (i : I) → id' (loop i) ≡ loop i
t2 i = refl

t3 : id' (loop i0) ≡ base
t3 = refl

t4 : (i : I) → flip (loop i) ≡ loop (~ i)
t4 i = refl

t5 : flip (loop i1) ≡ base
t5 = refl


data Interval : Set where
  l r : Interval
  seg : l ≡ r

toNat : Interval → Nat
toNat l = 3
toNat r = 3
toNat (seg i) = 3

t7 : (i : I) → toNat (seg i) ≡ 3
t7 i = refl

-- an eliminator whose path case uses the endpoints of another path
data N : Set where
  nz : N
  ns : N → N
  sq : ∀ n → ns n ≡ n

collapse : N → Nat
collapse nz = 0
collapse (ns n) = collapse n
collapse (sq n i) = collapse n

t8 : collapse (ns (ns nz)) ≡ 0
t8 = refl

t9 : (i : I) → collapse (sq (ns nz) i) ≡ 0
t9 i = refl
