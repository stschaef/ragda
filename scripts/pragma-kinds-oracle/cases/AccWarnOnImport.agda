module AccWarnOnImport where
{-# WARNING_ON_IMPORT "this module is deprecated" #-}
data Bool : Set where
  true false : Bool
