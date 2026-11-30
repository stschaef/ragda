module AccRecordOpenFieldInstance where
-- TypeTopology Categories.Notation.Pre: a field type is checked by isType_,
-- whose fallback isType' gets the scoped expression (Rules/Term.hs:118), so
-- the instance goal in `hom a b` sees the copy `open Notation W` made.
-- The instance search is filtered by that scope (isNameInScope).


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
  open Notation W
  field x : {a b : WC.obj W} → hom a b → Set
