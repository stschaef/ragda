module RejImportWarnOnImport where
open import AccWarnOnImport
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
ok : T false
ok = tt
