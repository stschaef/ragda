module RejConeImportError where

open import ErrLib

-- The cone's first hole is a type error in `ErrLib`, so a rejection here is
-- still a rejection agda makes (at the import); `verdict_in_cone` keeps the
-- 42 rather than demoting it (pinned by `ragda-exit`).
bad : Bool
bad = zero
