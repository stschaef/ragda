-- Re-exports everything of InstDepA *except* the instance `top`.
module InstDepB where

open import InstDepA public using (B2; yes; no; Box; box; get)
