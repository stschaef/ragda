module RejPatSynInstHidden where

-- Hidden is not instance: `{d}` on the right does not license `{{d}}`.
data D : Set where
  c : {D} → D

pattern p {{d}} = c {d}
