{-# OPTIONS -v tc.lhs:10 -vtc.cc:15 #-}
module AccVerbose where
data Bool : Set where
  true false : Bool
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
ok : T true
ok = tt
