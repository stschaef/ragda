module AccReflCopyData102 where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Sigma
len : {A : Set} → List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)
macro
  ncl : Name → Term → TC ⊤
  ncl n hole = bindTC (getDefinition n) λ where
    (function cs) → unify hole (lit (nat (len cs)))
    (data-type _ cs) → unify hole (lit (nat (100 + len cs)))
    (record-type _ fs) → unify hole (lit (nat (200 + len fs)))
    (data-cons _ _) → unify hole (lit (nat 300))
    axiom → unify hole (lit (nat 400))
    prim-fun → unify hole (lit (nat 500))
    _ → unify hole (lit (nat 600))
module M (A : Set) where
  g : Nat → Nat
  g x = x
  data D : Set where c d : D
  record R : Set where
    field x : A
module N = M Nat
record S : Set where
  field p : Nat
t : ncl N.D ≡ 102
t = refl
