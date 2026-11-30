{-# OPTIONS --no-termination-check #-}
module L where

-- Every opt-out whose audit footprint must survive an interface:
--
-- * `--no-termination-check` over a record (`RecordData::termination_off`;
--   `recTerminates` stays Nothing, so without the serialised bit the
--   importer's audit cannot tell "skipped" from "never reached" and refuses
--   warm while accepting cold) and over a function
--   (`FunctionFlags::TERMINATION_CANCELLED`);
-- * NO_UNIVERSE_CHECK on a data type and on a record
--   (`universe_check_off`; without it the importer's universe row claims Ran
--   for a type whose fitSort was skipped).

data N : Set where
  z : N
  s : N → N

record S : Set where
  coinductive
  field
    hd : N
    tl : S
open S public

ones : S
hd ones = s z
tl ones = ones

loop : N → N
loop n = loop n

{-# NO_UNIVERSE_CHECK #-}
data U : Set where
  c : Set → U

{-# NO_UNIVERSE_CHECK #-}
record R : Set where
  field A : Set
