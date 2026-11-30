module AccPatSynOverloaded where

-- Two synonyms of one name and one shape merge (mergePatternSynDefs), and the
-- constructor is then disambiguated by the type.

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

data A : Set where
  a : A
  a' : A

data B : Set where
  b' : B
  b : B

module MA where
  pattern p = a

module MB where
  pattern p = b

open MA
open MB

isA : A → Bool
isA p = true
isA _ = false

isB : B → Bool
isB p = true
isB _ = false

t1 : isA a ≡ true
t1 = refl

t2 : isA a' ≡ false
t2 = refl

t3 : isB b ≡ true
t3 = refl

t4 : isB b' ≡ false
t4 = refl
