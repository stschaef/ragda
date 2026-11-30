module RejPolarity where
data Bool : Set where
  true false : Bool
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
postulate
  F : Set → Set
{-# POLARITY F ++ #-}
x : Set
x = F Bool
ok : T false
ok = tt
