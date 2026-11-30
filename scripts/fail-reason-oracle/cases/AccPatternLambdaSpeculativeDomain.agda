-- test/Succeed/Issue4261 without the hole: the lambda is checked first,
-- against a domain meta `argsT` made by dontUseTargetType itself, so the
-- blocked record pattern must be caught *there* (postponeOnBlockedPattern,
-- Rules/Term.hs:624-633) or the reset forgets the meta and re-raises.
module AccPatternLambdaSpeculativeDomain where

record Sg (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

ppa : {A : Set} {B : A → Set} → (x : A) → ((x' : A) → B x') → B x
ppa x f = f x

postulate
  Bool : Set
  b    : Bool
  bar  : ((Sg Bool (λ _ → Bool)) → Bool) → Bool

foo : Bool
foo = ppa (λ (_ , _) → b) bar
