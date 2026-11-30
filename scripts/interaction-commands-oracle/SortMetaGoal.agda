-- An unsolved sort meta in a postulate's type is listed, not refused
-- (test/interaction/Issue453).
module SortMetaGoal where

postulate
  A     : Set
  fails : {x : _} → A
