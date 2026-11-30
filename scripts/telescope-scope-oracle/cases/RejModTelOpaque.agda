module RejModTelOpaque where

-- AccModTelOpaque without the `unfolding`: X stays opaque.
module M (A : Set₂) where

  opaque
    X : Set₂
    X = A

module N (let open M Set₁) where

  opaque
    Y : X
    Y = Set
