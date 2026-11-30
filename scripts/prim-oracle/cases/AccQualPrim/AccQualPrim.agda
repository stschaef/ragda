module AccQualPrim where

-- `scopeLookup'` step 3: a qualified name reached through `scopeImports`.
postulate F : (a : Agda.Primitive.Level) → Set a → Set a
