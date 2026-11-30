module RejGeneralizeOrder where

open import Smoke.Base hiding ([]; _∷_)
open import Smoke.Generalize

-- Generalised arguments are bound in dependency order: A before n.
three : Vec ℕ 3
three = replicate {n = 3} {A = ℕ} 7
