{-# OPTIONS --warning=error #-}
module RejWarningOnUsageWerror where

-- The twin: under -Werror the UserWarning is fatal.
id : {A : Set} → A → A
id x = x

old = id

{-# WARNING_ON_USAGE old "Deprecated: use id" #-}

use : {A : Set} → A → A
use = old
