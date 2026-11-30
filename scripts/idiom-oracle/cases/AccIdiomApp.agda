-- ⦇ f a b ⦈ = pure f <*> a <*> b (stdlib's Data.Irrelevant.zipWith shape)
module AccIdiomApp where
open import IBase
t : ⦇ _+_ (just one) (just two) ⦈ ≡ just three
t = refl
u : ⦇ _+_ (just one) nothing ⦈ ≡ nothing
u = refl
