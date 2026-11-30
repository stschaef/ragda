{-# OPTIONS --cubical #-}
-- Twin of AccWithTransp: the body of one with-clause has the wrong type
-- (`tr P true` is not `tr P false` for a variable path P).
module RejWithTranspWrong where
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

tr : Bool ≡ Bool → Bool → Bool
tr p a = transp (λ i → p i) i0 a

data Table (P : Bool ≡ Bool) : Set where
  inspect : (b : Bool) → tr P false ≡ b → Table P

postulate table : ∀ P → Table P

f : ∀ P → tr P false ≡ tr P false
f P with table P
f P | inspect false p = λ _ → tr P false
f P | inspect true p = λ _ → tr P true
