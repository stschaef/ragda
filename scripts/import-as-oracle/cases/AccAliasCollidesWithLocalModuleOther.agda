-- The other half of the collision: the name the *local* module contributes.
module AccAliasCollidesWithLocalModuleOther where
module L where
  postulate y : Set
import AsLib as L
q : Set
q = L.y
