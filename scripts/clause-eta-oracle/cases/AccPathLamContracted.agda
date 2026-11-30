{-# OPTIONS --cubical #-}
-- `etaOnce` contracts the *path* lambda `λ i → D i` in `T`'s stored body to
-- `D` (`etaLam` does not ask what the lambda is typed at), so `T` is
-- `transport D`, and `transport`'s `p i` builds `Def D [IApply _ _ i]`.  The
-- Kan operations read a type line's arguments with `allApplyElims`, for
-- which an `IApply` is an argument (`Syntax/Internal/Elim.hs:41`), so
-- `transp-D` still fires.  `Cubical.HITs.James.Inductive.Reduced`'s
-- `pathToEquiv (λ i → 𝕁Path∞ i)`.
module AccPathLamContracted where

open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

transport : {A B : Set} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

data D (i : I) : Set where
  c : Bool → D i

T : D i0 → D i1
T = transport (λ i → D i)

t : T (c true) ≡ c true
t = λ _ → c true

-- The same line, not stored (so not contracted).
t' : transport (λ i → D i) (c true) ≡ c true
t' = λ _ → c true
