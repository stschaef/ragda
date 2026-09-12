-- The same postulate with no --safe: plain `agda` accepts it, so a fix that
-- rejects every postulate rather than every postulate *under --safe* fails.
module AccPostulateUnsafe where

data Empty : Set where

postulate inhabitant : Empty
