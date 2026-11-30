-- A copied datatype used non-positively: the copy carries the original's
-- argument occurrences (`defArgOccurrences d `apply` ts'`), and `Box`'s
-- parameter occurs negatively.  agda: [NotStrictlyPositive].
module RejCopyDataNonPos where
open import Prelude0

module M (B : Set) where
  data Box (A : Set) : Set where
    box : (A → B) → Box A

module N = M Bool

data Bad : Set where
  bad : N.Box Bad → Bad
