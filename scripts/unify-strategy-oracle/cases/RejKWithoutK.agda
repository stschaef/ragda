-- The K rule under --without-K (upstream's Fail/WithoutK1): `x =?= x` is
-- reflexive, Deletion is refused (Unify.hs:541), no other rule applies, and
-- the certified UnifyStuck is [SplitError.UnificationStuck].  It used to be
-- an exit-86 refusal; a Deletion let through would prove K.
{-# OPTIONS --without-K #-}
module RejKWithoutK where

data _≡_ {A : Set} (x : A) : A -> Set where
  refl : x ≡ x

K : {A : Set} (P : {x : A} -> x ≡ x -> Set) ->
    (∀ x -> P (refl {x = x})) ->
    ∀ {x} (x≡x : x ≡ x) -> P x≡x
K P p refl = p _
