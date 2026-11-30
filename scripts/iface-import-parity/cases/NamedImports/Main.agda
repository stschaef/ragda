module Main where
-- Every name an importer matches against an imported definition (see Lib).  The NamedImportRej* twins misspell one each.
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Lib

v1 : Vec Nat 1
v1 = cons {n = 0} 3 []

v2 : Vec Nat 1
v2 = cons {A = Nat} {n = 0} 3 []

len : {k : Nat} → Vec Nat k → Nat
len [] = 0
len (cons {n = m} _ _) = suc m

p : Pair Nat Nat
p = record { snd = 2 ; fst = 1 }

t1 : fst p ≡ 1
t1 = refl

p2 : Pair Nat Nat
fst p2 = 3
snd p2 = 4

t2 : snd p2 ≡ 4
t2 = refl

t3 : Par.pick {X = Nat} 5 {which = 0} ≡ 5
t3 = refl

t4 : idG {Gen = Nat} 4 ≡ 4
t4 = refl

t5 : h {p = 1} {r = 2} ≡ 3
t5 = refl
