module Main where
open import Re

f : Nat → Nat
f two   = 10
f three = 20
f four  = 40
f five  = 50
f n     = n

t1 : f 2 ≡ 10
t1 = refl
t2 : f 3 ≡ 20
t2 = refl
t3 : f four ≡ 40
t3 = refl
t4 : f 5 ≡ 50
t4 = refl
t5 : pred2 two ≡ 0
t5 = refl

-- Synonyms in expressions.
v : Vec Nat two
v = pair 1 2

l : List Nat
l = single three

w : Vec Nat 1
w = single four

len : List Nat → Nat
len (single _) = 1
len (_ :> _ :> xs) = two
len _ = 0

t6 : len l ≡ 1
t6 = refl
t7 : len (1 :> 2 :> []) ≡ 2
t7 = refl

lastV : ∀ {A} → Vec A 1 → A
lastV (single x) = x

t8 : lastV w ≡ 4
t8 = refl

g : Vec Nat two → Nat
g (cons {n = n} x (cons y [])) = x + y + n

t9 : g v ≡ 4
t9 = refl

u : Wrap → Nat
u (wrapped n) = n

t10 : u (wrapped two) ≡ 2
t10 = refl

t11 : headV (pair five 1) ≡ 5
t11 = refl
