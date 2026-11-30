module AccRoundTrip where
open import Agda.Builtin.String
open import Agda.Builtin.List
open import Agda.Builtin.Char
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
rep : Nat → List Char
rep zero    = []
rep (suc n) = 'z' ∷ rep n
_ : primStringFromList (primStringToList "héllo") ≡ "héllo"
_ = refl
