module RejUselessPublicImportNotReexported where

open import WAUselessPublic

-- `import … as B public` without `open` exports no B.
x : B.Bool
x = B.true
