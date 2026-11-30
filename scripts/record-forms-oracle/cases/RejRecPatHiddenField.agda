-- Hidden fields are placed by name (Agda issue #2494): blue is the Blue field.
module RejRecPatHiddenField where

postulate
  Red Blue : Set

record Colors : Set where
  field
    {red}  : Red
    {blue} : Blue

f : Colors → Red
f record { blue = blue } = blue
