module AccImportWarnOnImport where
open import AccWarnOnImport
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
ok : T true
ok = tt
