-- As AccSectionMetaLaterSolve, but nothing inside the module solves `_m`:
-- the section's end freezes it, and a use outside cannot solve it.
-- agda: rejects (unsolved constraint).
module RejSectionMetaSolvedOutside where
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

B : (u : Level) (R : Set u) (_<_ : R → R → Set u) (t : Tr {u}) → M.A R _<_ t → R
B u R _<_ t p = Pair.fst p
