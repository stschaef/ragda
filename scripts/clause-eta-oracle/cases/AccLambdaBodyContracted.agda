-- A clause body written as an eta-redex is stored contracted
-- (`cs <- instantiateFull cs`, `Rules/Def.hs:355`; `etaOnce`), so
-- `normalise (h b)` is `b .+`, not a lambda.  The flipped body is not an
-- eta-redex and stays a lambda.
module AccLambdaBodyContracted where

open import EtaCommon

h : {A : Set} → BStr A → A → A → A
h B = λ x y → BStr._+_ B x y

flipped : {A : Set} → BStr A → A → A → A
flipped B = λ x y → BStr._+_ B y x

module _ {A : Set} (b : BStr A) where
  t1 : headIsPlus (h b) ≡ true
  t1 = refl

  t2 : headIsPlus (flipped b) ≡ false
  t2 = refl
