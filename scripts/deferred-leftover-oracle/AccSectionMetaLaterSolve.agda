-- A module-telescope meta that is not generalised (the level of T.Tr, as
-- TypeTopology Games.alpha-beta's `Xt : 𝑻`): declaration A leaves `_m ≤ u`,
-- declaration B in the same module solves `_m := u`.  agda: accepts.
module AccSectionMetaLaterSolve where
open import Agda.Primitive

record Pair {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor _,_
  field fst : A
        snd : B

record Unit {u : Level} : Set u where
  constructor tt

module T {u : Level} where
  data Tr : Set (lsuc u) where
    leaf : Tr
  Path : Tr → Set u
  Path leaf = Unit

open T

variable v : Level

module M {u : Level} (R : Set u) (_<_ : R → R → Set v) (t : Tr) where
  A : Set u
  A = Pair R (Path t)

  B : Path {u} t → Path t
  B x = x

  C : A → R
  C p = Pair.fst p
