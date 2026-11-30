{-# OPTIONS --cubical #-}
module RejInlineUnderappliedDiag where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive

cong : ∀ {a b} {A : Set a} {B : A → Set b} (f : (x : A) → B x) {x y : A} (p : x ≡ y)
     → PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
{-# INLINE cong #-}

data H : Set where
  η : H
  sq : (x y : H) (p q : x ≡ y) → p ≡ q

postulate C : Set
postulate c : C
postulate Cset : (x y : C) (p q : x ≡ y) → p ≡ q

fun : H → C
fun η = c
fun (sq x y p q i j) = Cset (fun x) (fun y) (cong fun p) (cong fun (λ k → sq x y p q k k)) i j
