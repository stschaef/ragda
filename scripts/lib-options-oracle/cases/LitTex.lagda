A literate LaTeX module.  This prose line ends in a full stop.

\begin{code}
module LitTex where
data Bool : Set where
  true false : Bool
\end{code}

More prose, with {- and -- in it.

\begin{code}
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
\end{code}
