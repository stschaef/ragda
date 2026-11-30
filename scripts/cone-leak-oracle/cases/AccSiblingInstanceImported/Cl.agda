module Cl where
record C (A : Set) : Set where
  field it : A
open C {{...}} public
