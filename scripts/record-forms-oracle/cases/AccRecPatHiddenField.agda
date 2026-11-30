-- The accepting twin of RejRecPatHiddenField.
module AccRecPatHiddenField where

postulate
  Red Blue : Set

record Colors : Set where
  field
    {red}  : Red
    {blue} : Blue

f : Colors → Red
f record { red = r } = r

g : Colors → Blue
g record { red = r ; blue = b } = b
