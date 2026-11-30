-- Emit `crates/agda-syntax/src/unicode/data_char.rs`: the `Data.Char` tables
-- that `Agda.TypeChecking.Primitive`'s character primitives are defined by.
--
-- Run with the *same* GHC that built the reference `agda` — that is the whole
-- provenance argument, exactly as for `gen-isprint-table.hs`:
--
--   runghc tools/gen-char-tables.hs > crates/agda-syntax/src/unicode/data_char.rs
--
-- Unlike `gen-isprint-table.hs` this covers the **full** Haskell `Char`
-- domain, surrogates included: `Literal::LitChar` stores a raw `u32` and
-- `'\xD800'` is a character Agda's lexer accepts.
import Data.Char

main :: IO ()
main = do
  putStr header
  emitPred "IS_LOWER" "isLower" isLower
  emitPred "IS_ALPHA" "isAlpha" isAlpha
  emitPred "IS_SPACE" "isSpace" isSpace
  emitPred "IS_DIGIT" "isDigit" isDigit
  emitPred "IS_HEX_DIGIT" "isHexDigit" isHexDigit
  emitPred "IS_ASCII" "isAscii" isAscii
  emitPred "IS_LATIN1" "isLatin1" isLatin1
  emitPred "IS_PRINT" "isPrint" isPrint
  emitMap "TO_UPPER" "toUpper" toUpper
  emitMap "TO_LOWER" "toLower" toLower
  putStr trailer

header :: String
header = unlines
  [ "//! `Data.Char`, as tables: the ten functions"
  , "//! `Agda.TypeChecking.Primitive`'s `primitiveFunctions` names for the"
  , "//! character primitives of `Agda.Builtin.Char`."
  , "//!"
  , "//! # Provenance"
  , "//!"
  , "//! **Generated — do not edit by hand.**  `tools/gen-char-tables.hs`, run"
  , "//! under the same GHC that built the reference `agda` (9.10.3), prints this"
  , "//! file.  The argument is the same one [`super::is_print`] makes: these are"
  , "//! GHC's own Unicode tables, so a table lifted out of GHC agrees with the"
  , "//! `agda` binary by construction, whereas a third-party Unicode crate would"
  , "//! agree only by coincidence of Unicode version."
  , "//!"
  , "//! A wrong answer here is not an error message: `primCharToNat`,"
  , "//! `primIsLower` and friends are arithmetic the conversion checker"
  , "//! *believes*, so a single wrong bit makes a false equality typecheck."
  , "//! That is why the tables are generated rather than reasoned out."
  , "//!"
  , "//! # Why `u32` and not `char`"
  , "//!"
  , "//! Haskell's `Char` spans the surrogates `U+D800..U+DFFF` and Rust's `char`"
  , "//! does not; `Literal::LitChar` therefore stores a raw code point (see its"
  , "//! doc comment).  These tables are indexed the same way and cover the whole"
  , "//! 0..=0x10FFFF range, so no caller has to decide what a surrogate means."
  , ""
  , "/// Membership in a sorted, disjoint list of inclusive ranges."
  , "fn in_ranges(t: &[(u32, u32)], c: u32) -> bool {"
  , "    t.binary_search_by(|&(lo, hi)| {"
  , "        if c < lo {"
  , "            std::cmp::Ordering::Greater"
  , "        } else if c > hi {"
  , "            std::cmp::Ordering::Less"
  , "        } else {"
  , "            std::cmp::Ordering::Equal"
  , "        }"
  , "    })"
  , "    .is_ok()"
  , "}"
  , ""
  , "/// The image of `c` under a sorted list of (code point, image) pairs,"
  , "/// which is `c` itself when the character is not in the list."
  , "fn mapped(t: &[(u32, u32)], c: u32) -> u32 {"
  , "    match t.binary_search_by_key(&c, |&(k, _)| k) {"
  , "        Ok(i) => t[i].1,"
  , "        Err(_) => c,"
  , "    }"
  , "}"
  , ""
  ]

trailer :: String
trailer = unlines
  [ "#[cfg(test)]"
  , "mod tests {"
  , "    use super::*;"
  , ""
  , "    /// Every range table is sorted, disjoint and non-empty, which is what"
  , "    /// makes the binary search in `in_ranges` a decision procedure rather"
  , "    /// than a guess."
  , "    #[test]"
  , "    fn range_tables_are_sorted_and_disjoint() {"
  , "        for t in [IS_LOWER, IS_ALPHA, IS_SPACE, IS_DIGIT, IS_HEX_DIGIT, IS_ASCII, IS_LATIN1, IS_PRINT] {"
  , "            assert!(!t.is_empty());"
  , "            for w in t.windows(2) {"
  , "                assert!(w[0].1 < w[1].0, \"overlap or disorder at {w:?}\");"
  , "            }"
  , "            for &(lo, hi) in t {"
  , "                assert!(lo <= hi);"
  , "                assert!(hi <= 0x10FFFF);"
  , "            }"
  , "        }"
  , "        for t in [TO_UPPER, TO_LOWER] {"
  , "            for w in t.windows(2) {"
  , "                assert!(w[0].0 < w[1].0, \"disorder at {w:?}\");"
  , "            }"
  , "        }"
  , "    }"
  , ""
  , "    /// The four ASCII-only predicates are defined in `base` by an explicit"
  , "    /// inequality, not by a Unicode property.  Asserting that shape against"
  , "    /// the *generated* table is how a generator run against the wrong GHC,"
  , "    /// or a truncated paste, is caught: it is the one part of this file"
  , "    /// whose right answer is known without consulting GHC."
  , "    #[test]"
  , "    fn the_ascii_only_predicates_have_their_base_definitions() {"
  , "        assert_eq!(IS_DIGIT, &[(0x30, 0x39)]);"
  , "        assert_eq!(IS_HEX_DIGIT, &[(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]);"
  , "        assert_eq!(IS_ASCII, &[(0x00, 0x7F)]);"
  , "        assert_eq!(IS_LATIN1, &[(0x00, 0xFF)]);"
  , "    }"
  , ""
  , "    /// This file's `isPrint` and `unicode.rs`'s pre-existing, separately"
  , "    /// generated `is_print` must agree everywhere outside the surrogates"
  , "    /// (which the older table omits).  Two independent runs of the same"
  , "    /// probe agreeing over 1.1M code points is the strongest check"
  , "    /// available without GHC in the loop."
  , "    #[test]"
  , "    fn is_print_agrees_with_the_older_table() {"
  , "        for c in 0u32..=0x10FFFF {"
  , "            let Some(ch) = char::from_u32(c) else { continue };"
  , "            assert_eq!(is_print(c), super::super::is_print(ch), \"U+{c:04X}\");"
  , "        }"
  , "    }"
  , ""
  , "    /// Surrogates are general category `Cs`: not printable, not letters,"
  , "    /// and fixed by both case mappings.  The older `is_print` cannot even"
  , "    /// be asked, which is why this file exists."
  , "    #[test]"
  , "    fn surrogates_are_answered() {"
  , "        for c in 0xD800u32..=0xDFFF {"
  , "            assert!(!is_print(c));"
  , "            assert!(!is_alpha(c));"
  , "            assert!(!is_lower(c));"
  , "            assert_eq!(to_upper(c), c);"
  , "            assert_eq!(to_lower(c), c);"
  , "        }"
  , "    }"
  , ""
  , "    /// The handful of answers a reader can check against a Unicode chart."
  , "    #[test]"
  , "    fn spot_checks() {"
  , "        assert!(is_lower(u32::from('a')) && !is_lower(u32::from('A')));"
  , "        assert!(is_alpha(u32::from('a')) && !is_alpha(u32::from('0')));"
  , "        assert!(is_alpha(0x03B1) && is_lower(0x03B1)); // GREEK SMALL ALPHA"
  , "        assert!(is_space(u32::from(' ')) && is_space(u32::from('\\n')));"
  , "        assert!(!is_space(u32::from('a')));"
  , "        assert_eq!(to_upper(u32::from('a')), u32::from('A'));"
  , "        assert_eq!(to_lower(u32::from('Z')), u32::from('z'));"
  , "        assert_eq!(to_upper(u32::from('1')), u32::from('1'));"
  , "        // German sharp s has no single-character uppercase, so `toUpper`"
  , "        // fixes it — the case that catches a naive ASCII-shift."
  , "        assert_eq!(to_upper(0x00DF), 0x00DF);"
  , "    }"
  , "}"
  ]

domain :: [Int]
domain = [0 .. 0x10FFFF]

rustName :: String -> String
rustName = map toLower

emitPred :: String -> String -> (Char -> Bool) -> IO ()
emitPred nm hs p = do
  putStrLn ("/// `Data.Char." ++ hs ++ "`: the inclusive ranges where it is `True`.")
  putStrLn ("const " ++ nm ++ ": &[(u32, u32)] = &[")
  mapM_ pr (ranges [c | c <- domain, p (chr c)])
  putStrLn "];"
  putStrLn ""
  putStrLn ("/// `Data.Char." ++ hs ++ "`.")
  putStrLn "#[must_use]"
  putStrLn ("pub fn " ++ rustName nm ++ "(c: u32) -> bool {")
  putStrLn ("    in_ranges(" ++ nm ++ ", c)")
  putStrLn "}"
  putStrLn ""
  where
    pr (lo, hi) = putStrLn ("    (0x" ++ hex lo ++ ", 0x" ++ hex hi ++ "),")

emitMap :: String -> String -> (Char -> Char) -> IO ()
emitMap nm hs f = do
  putStrLn ("/// `Data.Char." ++ hs ++ "`: every `c` whose image differs from it.")
  putStrLn ("const " ++ nm ++ ": &[(u32, u32)] = &[")
  mapM_ pr [(c, ord (f (chr c))) | c <- domain, ord (f (chr c)) /= c]
  putStrLn "];"
  putStrLn ""
  putStrLn ("/// `Data.Char." ++ hs ++ "`.")
  putStrLn "#[must_use]"
  putStrLn ("pub fn " ++ rustName nm ++ "(c: u32) -> u32 {")
  putStrLn ("    mapped(" ++ nm ++ ", c)")
  putStrLn "}"
  putStrLn ""
  where
    pr (c, d) = putStrLn ("    (0x" ++ hex c ++ ", 0x" ++ hex d ++ "),")

ranges :: [Int] -> [(Int, Int)]
ranges [] = []
ranges (x:xs) = go x x xs
  where
    go lo hi [] = [(lo, hi)]
    go lo hi (y:ys)
      | y == hi + 1 = go lo y ys
      | otherwise = (lo, hi) : go y y ys

hex :: Int -> String
hex n = let s = showHexN n in replicate (max 0 (4 - length s)) '0' ++ s
  where
    showHexN 0 = "0"
    showHexN m = goh m ""
    goh 0 acc = acc
    goh m acc = goh (m `div` 16) ("0123456789ABCDEF" !! (m `mod` 16) : acc)
