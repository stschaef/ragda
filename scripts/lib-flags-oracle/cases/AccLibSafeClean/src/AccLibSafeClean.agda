module AccLibSafeClean where

data Unit : Set where
  unit : Unit

id : Unit -> Unit
id x = x
