module RejModulePatternGen where
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

-- A pattern binder in a *generalising* module telescope (ccl
-- Cubical.Algebra.AbGroup.Base: `module _ ((G , abgroupstr _ _ _ GisGroup)
-- : AbGroup ℓ)`).  generalizeTelescope re-binds the telescope after
-- generalising ℓ and must carry its let bindings across (#3470,
-- Generalize.hs `letbinds'`).

private variable ℓ : Level

T : Bool → Set
T true  = Nat
T false = Bool

record Str (A : Set ℓ) : Set ℓ where
  constructor str
  field
    z : A
    s : A

Thing : (ℓ : Level) → Set (lsuc ℓ)
Thing ℓ = Σ (Set ℓ) Str

module _ ((G , str Z S) : Thing ℓ) (k : Nat) where
  pickS : G
  pickS = S

-- S is the second field: pickS (Nat , str 1 2) is 2, so T (… == 1) is Bool.
check : T (pickS (Nat , str 1 2) 7 == 1)
check = 0
