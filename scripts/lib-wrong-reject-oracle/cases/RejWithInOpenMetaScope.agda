-- Twin of AccWithInOpenMeta: the signature's meta cannot be solved by a
-- term mentioning the clause's variable (agda: MetaCannotDependOn).
module RejWithInOpenMetaScope where

open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

postulate
  f : Nat → Nat
  P : Nat → Set
  p : ∀ {n} → P n

test : Nat → P _
test x with f x in eq
... | y = p {f x}
