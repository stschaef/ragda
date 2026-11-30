{-# OPTIONS -W ThisIsAnUnknownWarning -WnoUselessAbstract #-}
module RejWarnWords where
data Bool : Set where
  true false : Bool
data ⊤ : Set where
  tt : ⊤
data ⊥ : Set where
T : Bool → Set
T true = ⊤
T false = ⊥
ok : T false
ok = tt
