-- Two aliases in one file, each reaching its own module.
module AccTwoAliases where
import AsLib  as L
import AsLib2 as K
q : L.A
q = L.foo
r : K.B
r = K.qux
