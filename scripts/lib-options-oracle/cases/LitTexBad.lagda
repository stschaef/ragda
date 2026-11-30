Prose first.

\begin{code}
module LitTexBad where
data Bool : Set where
  true false : Bool
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
\end{code}

The second block is wrong, and only an illiterate that keeps it sees that.

\begin{code}
bad : true ≡ false
bad = refl
\end{code}
