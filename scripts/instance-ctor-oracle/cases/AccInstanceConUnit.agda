module AccInstanceConUnit where
open import Agda.Builtin.Unit

postulate
  f : {{_ : ⊤}} → Set

g : Set
g = f
