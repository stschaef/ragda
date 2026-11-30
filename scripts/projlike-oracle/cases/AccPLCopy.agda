module AccPLCopy where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

-- Module copies of a projection-like function (applySection's copyDef keeps
-- the Projection with projIndex reduced, Monad/Signature.hs:726), under a
-- telescope of a different length from the arguments the application
-- supplied.
module M (X : Set) where
  record P (A : Set) : Set where
    constructor mk
    field the : A
    other : X → X
    other x = x

  get : (A : Set) → P A → A
  get A p = P.the p

  -- Used inside its own parameterised module: inferHeadDef applies the
  -- module parameter X (freeVarsToApply) before the user's arguments.
  inside : (p : P Bool) → get Bool p ≡ P.the p
  inside p = refl

  inside2 : get Nat (mk 3) ≡ 3
  inside2 = refl

module N (Y Z : Set) = M (Y → Z)
module O = M Nat

t1 : N.get Bool Nat Bool (N.mk true) ≡ true
t1 = refl

t2 : (p : O.P Bool) → O.get Bool p ≡ O.P.the p
t2 p = refl

t3 : (p : N.P Bool Bool Nat) → N.get Bool Bool Nat p ≡ M.get (Bool → Bool) Nat p
t3 p = refl

open M Bool
t4 : (p : P Nat) → get Nat p ≡ P.the p
t4 p = refl
