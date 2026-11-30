module AccPiPatternCurry where
open import Agda.Builtin.Sigma

-- Cubical.Data.Sigma.Properties' curryIso domain, as a plain function.
curry' : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
       → (((a , b) : Σ A B) → C a b) → (a : A) (b : B a) → C a b
curry' f a b = f (a , b)

uncurry' : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
         → ((a : A) (b : B a) → C a b) → ((a , b) : Σ A B) → C a b
uncurry' f p = f (fst p) (snd p)
