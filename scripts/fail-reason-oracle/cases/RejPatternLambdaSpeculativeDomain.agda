-- tag: ShouldBeRecordPattern
-- The twin of AccPatternLambdaSpeculativeDomain: `bar` solves the lambda's
-- domain to a data type, so the postponed pair pattern must fail when it is
-- resumed.
module RejPatternLambdaSpeculativeDomain where

record Sg (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

ppa : {A : Set} {B : A → Set} → (x : A) → ((x' : A) → B x') → B x
ppa x f = f x

postulate
  Bool : Set
  b    : Bool
  bar  : (Nat → Bool) → Bool

foo : Bool
foo = ppa (λ (_ , _) → b) bar
