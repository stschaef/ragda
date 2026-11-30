import Data.Char (isPrint, chr)

-- Emit the ranges of code points for which Haskell's isPrint is False,
-- skipping surrogates (not representable as a Rust char).
main :: IO ()
main = mapM_ pr (ranges [c | c <- [0 .. 0x10FFFF], not (surrogate c), not (isPrint (chr c))])
  where
    surrogate c = c >= 0xD800 && c <= 0xDFFF
    ranges [] = []
    ranges (x:xs) = go x x xs
      where
        go lo hi [] = [(lo, hi)]
        go lo hi (y:ys)
          | y == hi + 1 || (hi + 1 == 0xD800 && y == 0xE000) = go lo y ys
          | otherwise = (lo, hi) : go y y ys
    pr (lo, hi) = putStrLn ("        (0x" ++ hex lo ++ ", 0x" ++ hex hi ++ "),")
    hex n = let s = showHexN n in replicate (max 0 (4 - length s)) '0' ++ s
    showHexN 0 = "0"
    showHexN n = go n "" where
      go 0 acc = acc
      go m acc = go (m `div` 16) ("0123456789ABCDEF" !! (m `mod` 16) : acc)
