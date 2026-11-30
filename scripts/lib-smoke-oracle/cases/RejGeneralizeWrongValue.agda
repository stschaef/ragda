module RejGeneralizeWrongValue where

open import Smoke.Base hiding ([]; _∷_)
open import Smoke.Generalize

_ : Sized.size (sized (three′ ++ three′)) ≡ 3
_ = refl
