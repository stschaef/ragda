{-# OPTIONS --rewriting #-}
module RewriteConParsSpecific where

-- RewriteConstructorParametersNotGeneral: a rule for a constructor at
-- particular parameters.  The body names the constructor as the scope has
-- it and prints the parameters.
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
{-# BUILTIN REWRITE _≡_ #-}

data D (A B : Set) : Set where
  c c' : D A B

postulate rew : c {Bool} {Nat} ≡ c' {Bool} {Nat}

{-# REWRITE rew #-}
