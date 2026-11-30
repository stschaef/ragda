module B where
open import C public

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

map-length : {A B : Set} (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
map-length f []       = refl
map-length f (x ∷ xs) with length (map f xs) | map-length f xs
... | _ | refl = refl
