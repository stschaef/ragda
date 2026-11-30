{-# OPTIONS --cubical #-}
-- ccl census 2026-10-29: Cubical.Data.Bool.Properties `categorize` (ragda
-- SplitError.NotADatatype, agda accepts).  The with-function's type mentions
-- `transp (λ i → P i) i0 false`; checkInternal of it meets the constructor
-- `i0` of the builtin data type `I`.  getFullyAppliedConType
-- (Datatypes.hs:113) treats it like any constructor; this port used the
-- splitting question (isDataOrRecordType), whose isInterval arm raised
-- NotADatatype.  RejWithTranspWrong is the twin with an ill-typed body;
-- RejWithInterval checks that splitting I is still refused.
module AccWithTransp where
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

tr : Bool ≡ Bool → Bool → Bool
tr p a = transp (λ i → p i) i0 a

data Table (P : Bool ≡ Bool) : Set where
  inspect : (b : Bool) → tr P false ≡ b → Table P

postulate table : ∀ P → Table P

f : ∀ P → tr P false ≡ tr P false
f P with table P
f P | inspect false p = λ _ → tr P false
f P | inspect true p = λ _ → tr P false
