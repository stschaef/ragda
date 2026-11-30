module RejWarnOnUsage where
data Bool : Set where
  true false : Bool
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
b : Bool
b = false
{-# WARNING_ON_USAGE b "do not use b" #-}
ok : T b
ok = tt
