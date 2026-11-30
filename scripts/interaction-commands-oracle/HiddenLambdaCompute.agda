-- An under-applied function computes to lambdas over its clause's pattern
-- variables (CompiledClause/Match.hs:87).  A hidden binder the checker
-- inserted is not printed (toConcrete's lamView, #3238): `transferOrigins`
-- marks it Inserted (Rules/LHS.hs:445).  A hidden pattern the user wrote is
-- printed.  test/interaction/CopatternTranslation's `dup'`.
module HiddenLambdaCompute where

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

dup' : ∀ {A} → A → A × A
dup' x = x , x

dupW : ∀ {A} → A → A × A
dupW {A} x = x , x

dupN : ∀ {A B : Set} → A → B → A × B
dupN {B = C} x y = x , y

mid : (A : Set) {B : Set} → A → B → A × B
mid A x y = x , y

midW : (A : Set) {B : Set} → A → B → A × B
midW A {B} x y = x , y

data ⊤ : Set where
  tt : ⊤

inst : {{_ : ⊤}} → ⊤ → ⊤
inst x = x
