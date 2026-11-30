module AccShortCatchall where

-- Succeed/Issue2168b's shape: a catch-all clause with FEWER patterns than the
-- position being split.  expandCatchalls eta-expands it first
-- (ensureNPatterns, CompiledClause/Compile.hs) so that the duplicate for
-- `true` binds the new position and applies the body to it.  The body
-- mentions the clause's own variable `x`, so a substitution that lands on
-- the wrong binder changes the answer (RejShortCatchall).

data Bool : Set where
  true false : Bool

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

f : Bool → Bool → Bool
f x false = true
f x = λ _ → x
f x true = true

ok : f false true ≡ false
ok = refl
