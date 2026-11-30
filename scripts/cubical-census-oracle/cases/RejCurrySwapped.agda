module RejCurrySwapped where

open import Agda.Primitive
open import Agda.Builtin.Sigma

curry : ∀ {a b c} {A : Set a} {B : A → Set b} {C : (x : A) → B x → Set c}
      → ((p : Σ A B) → C (fst p) (snd p)) → (x : A) → (y : B x) → C (fst (x , y)) y
curry f x y = f (x , x)
