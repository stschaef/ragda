-- Declaration A creates `_k` (Path's level) and leaves `_k ≤ u`; A's end
-- freezes `_k`, so B's `_k := u` cannot be made.  agda: rejects.
module RejDeclMetaFrozenLaterUse where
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

module M {u : Level} (R : Set u) where
  A : Set u
  A = Pair R (Path leaf)

  B : A → Pair R (Path {u} leaf)
  B x = x
