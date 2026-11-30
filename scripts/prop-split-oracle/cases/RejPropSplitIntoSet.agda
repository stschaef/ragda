-- ragda-error: SplitInProp
-- Large elimination out of a two-constructor proposition: if accepted,
-- `f a ≡ f b` holds by Prop's irrelevance, i.e. true ≡ false.
{-# OPTIONS --prop #-}
module RejPropSplitIntoSet where

data Bool : Set where
  true false : Bool

data P : Prop where
  a b : P

f : P → Bool
f a = true
f b = false
