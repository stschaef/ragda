module AccWrongInstanceDeclaration where

-- An instance whose target is a variable: WrongInstanceDeclaration, benign,
-- and the instance is not added (InstanceArguments.hs:1211).
module _ {A : Set} (P : A → Set) where

  instance
   postulate
    forbidden : {x : A} → P x
