module AccAmbConCandidateNonData where

open import Agda.Builtin.Nat

-- `get (mk 3)`: the ambiguous `mk` waits on the type the instance fixes.
-- Trying a candidate whose type is not a data or record type (a postulate,
-- a variable) wakes the disambiguation at that type, which is badCon,
-- ConstructorDoesNotTargetGivenType (Rules/Application.hs:1199): a type
-- error, so the candidate is discarded and the one at `A` is left.
-- (1lab Cat.Instances.Assemblies.Exponentials: `To-term V A` with `const …`.)

data A : Set where
  mk : Nat → A

data B : Set where
  mk : Nat → B

record C (T : Set) : Set where
  field get : T → Nat
open C ⦃ ... ⦄

postulate
  P : Set
  f : P → Nat

instance
  CA : C A
  CA .get (mk n) = n

  CP : C P
  CP .get = f

module _ (Q : Set) ⦃ _ : C Q ⦄ where
  test : Nat
  test = get (mk 3)
