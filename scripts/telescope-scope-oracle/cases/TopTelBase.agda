module TopTelBase where

-- Helper of the {Acc,Rej}TopTel* rows (not a row itself).
postulate
  X Γ Δ : Set
  P : X → Set
  f : Γ → X
  g : Γ → Δ → X

module R (x : X) where
  postulate s : P x
  t : P x
  t = s
