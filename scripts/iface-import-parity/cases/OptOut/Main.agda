module Main where
open import L

-- Checked with the termination check ON: the opt-outs belong to L's
-- certificate, and this module's audit (which covers the installed imports
-- too) must read them the same way whether L came from source or an image.
u : U
u = c N

r : R
r = record { A = N }

two : N
two = hd (tl ones)
