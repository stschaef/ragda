{-# OPTIONS -W ThisIsAnUnknownWarning -WnoUselessAbstract #-}
module AccWarnWords where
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
