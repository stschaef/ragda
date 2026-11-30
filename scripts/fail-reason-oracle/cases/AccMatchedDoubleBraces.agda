module AccMatchedDoubleBraces where

postulate A : Set

f : {{ a : A }} → A
f ⦃ a ⦄ = a

g : ⦃ a : A ⦄ → A
g {{ a }} = f {{ a }}
