module RejRecordOpenUsingNone where
-- AccRecordOpenFieldInstance with `using ()`: the copy is not in scope, so
-- it is not a candidate.


record WC : Set₁ where
  field
    obj : Set
    hom : obj → obj → Set

record HOM (W : WC) : Set₁ where
  field hom : WC.obj W → WC.obj W → Set
open HOM {{...}} public

module Notation (W : WC) where
  instance
    i : HOM W
    hom {{i}} = WC.hom W

record R (W : WC) : Set₁ where
  open Notation W using ()
  field x : {a b : WC.obj W} → hom a b → Set
