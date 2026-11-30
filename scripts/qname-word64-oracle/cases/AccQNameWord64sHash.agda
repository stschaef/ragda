module AccQNameWord64sHash where

open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
open import Agda.Builtin.Word
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection

postulate A : Set

hs : Name → Nat
hs x = primWord64ToNat (snd (primQNameToWord64s x))

w : Name → Nat
w x = primWord64ToNat (fst (primQNameToWord64s x))

-- The module half is Murmur64 (hash64, seed 0xdeadbeef) of the dotted name.
_ : hs (quote zero) ≡ 13537827747504913145
_ = refl

_ : hs (quote true) ≡ hs (quote false)
_ = refl

_ : w (quote zero) ≡ 8
_ = refl

_ : w (quote A) ≡ 2
_ = refl

-- primQNameLess is the (counter, module hash) order of NameId.
_ : primQNameLess (quote A) (quote zero) ≡ true
_ = refl

_ : primQNameLess (quote zero) (quote A) ≡ false
_ = refl

_ : primQNameLess (quote A) (quote A) ≡ false
_ = refl

-- Name equality through the injective encoding, as 1lab's Discrete-Name.
_ : primQNameEquality (quote A) (quote A) ≡ true
_ = refl
