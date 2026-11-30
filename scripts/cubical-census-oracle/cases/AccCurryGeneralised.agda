module AccCurryGeneralised where

open import Agda.Primitive
open import Agda.Builtin.Sigma

private
  variable
    ℓ ℓ' : Level
    A : Set ℓ
    B : A → Set ℓ
    C : (a : A) → B a → Set ℓ

curry : ((p : Σ A B) → C (fst p) (snd p)) → (x : A) → (y : B x) → C x y
curry f x y = f (x , y)
