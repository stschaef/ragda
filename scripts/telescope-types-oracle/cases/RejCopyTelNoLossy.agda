-- Without --lossy-unification there is no first-order shortcut: unsolved.
-- `ty ?X =?= ty A` is solved `?X := A` by the first-order shortcut
-- (Conversion.hs, `(Def f es, Def f' es') | f == f'`); by reduction it is
-- only `fst ?X = fst A`, which leaves the second component of `?X` open.
-- `ty` is a copy (two module applications deep) and `φ` is a parameter of
-- an anonymous module: both occurrences must keep the same head.
-- grammars-and-semantic-actions Theory.Instances.Monoid.Combinator.Core.
module RejCopyTelNoLossy where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

module P (N : Set) where
  TSet : Set₁
  TSet = Σ Set (λ A → A → N)
  ty : TSet → Set
  ty = fst

module Q (N : Set) where
  open P N public

open Q Nat

postulate
  F   : Set → Set
  use : {X : TSet} → F (ty X) → TSet

module _ {A : TSet} (φ : F (ty A)) where
  test : TSet
  test = use φ
