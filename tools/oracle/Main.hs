-- | @agda-token-oracle@ — the reference token-stream dumper for the rustagda
-- differential test harness.
--
-- This program links directly against the @Agda@ library (the very Haskell
-- sources we are porting) and dumps, for each input file, the exact token
-- stream produced by @Agda.Syntax.Parser.tokensParser@ — i.e. the output of
-- @Agda.Syntax.Parser.Lexer@ after the layout algorithm has inserted its
-- virtual braces and semicolons, with comments and pragmas retained.
--
-- The output format is documented in @docs/DIFFERENTIAL-TESTING.md@ and is
-- the /canonical/ format that @ragda --dump-tokens@ must reproduce byte for
-- byte.
--
-- Usage:
--
-- > agda-token-oracle [--root DIR] [--out-dir DIR] [--files-from FILE|-] [FILE...]
--
-- With @--out-dir@ each input @P@ is written to @DIR/P.tokens@ and a TSV
-- status line is printed on stdout; without it every dump goes to stdout.

{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE ViewPatterns        #-}

module Main (main) where

import           Control.Exception      (SomeException, evaluate, try)
import           Control.Monad          (forM_, unless, when)
import           Data.Char              (ord)
import           Data.List              (intercalate, isPrefixOf)
import           Data.Maybe             (fromMaybe)
import qualified Data.Text              as TS
import qualified Data.Text.Lazy         as TL
import           Numeric                (showHex)
import           System.Directory       (createDirectoryIfMissing, getCurrentDirectory,
                                         makeAbsolute, setCurrentDirectory)
import           System.Environment     (getArgs)
import           System.Exit            (exitFailure, exitSuccess)
import           System.FilePath        (takeDirectory, (<.>), (</>))
import           System.IO

import           GHC.Float              (castDoubleToWord64)

import           Agda.Syntax.Common     (FileType, Ranged (..))
import           Agda.Syntax.Literal    (Literal (..))
import           Agda.Syntax.Parser
import           Agda.Syntax.Parser.Tokens
import           Agda.Syntax.Position
import           Agda.Utils.FileName    (absolute)
import qualified Agda.Version           as V

------------------------------------------------------------------------
-- Format version

-- | Bump this whenever the emitted format changes in any way.  The driver
-- script stores it in the manifest and regenerates everything on a change.
formatVersion :: String
formatVersion = "1"

------------------------------------------------------------------------
-- Options

data Opts = Opts
  { optRoot      :: Maybe FilePath
  , optOutDir    :: Maybe FilePath
  , optFilesFrom :: [FilePath]
  , optFiles     :: [FilePath]
  }

defaultOpts :: Opts
defaultOpts = Opts Nothing Nothing [] []

usage :: String
usage = unlines
  [ "agda-token-oracle — reference Agda token-stream dumper (format v" ++ formatVersion ++ ")"
  , ""
  , "usage: agda-token-oracle [OPTIONS] [FILE...]"
  , ""
  , "  --root DIR         chdir to DIR first; all paths are relative to it"
  , "  --out-dir DIR      write DIR/<path>.tokens per input, TSV status on stdout"
  , "  --files-from FILE  read NUL- or newline-separated paths from FILE (- = stdin)"
  , "  --version          print the format version and the Agda version"
  , "  --help             this message"
  ]

parseOpts :: [String] -> Opts -> IO Opts
parseOpts [] o = return o { optFiles = reverse (optFiles o)
                          , optFilesFrom = reverse (optFilesFrom o) }
parseOpts (a : as) o = case a of
  "--help"    -> putStr usage >> exitSuccess
  "--version" -> do
    putStrLn ("agda-tokens " ++ formatVersion ++ " agda-" ++ V.version)
    exitSuccess
  "--root"       -> next (\v -> o { optRoot = Just v })
  "--out-dir"    -> next (\v -> o { optOutDir = Just v })
  "--files-from" -> next (\v -> o { optFilesFrom = v : optFilesFrom o })
  _ | "--" `isPrefixOf` a -> hPutStrLn stderr ("unknown option: " ++ a)
                             >> hPutStr stderr usage >> exitFailure
    | otherwise -> parseOpts as o { optFiles = a : optFiles o }
  where
    next f = case as of
      (v : rest) -> parseOpts rest (f v)
      []         -> hPutStrLn stderr (a ++ " needs an argument") >> exitFailure

------------------------------------------------------------------------
-- Main

main :: IO ()
main = do
  hSetEncoding stdout utf8
  hSetEncoding stderr utf8
  hSetBuffering stdout (BlockBuffering Nothing)
  opts0 <- getArgs >>= \as -> parseOpts as defaultOpts
  -- Resolve the output directory *before* chdir'ing into the corpus, so that
  -- a relative --out-dir can never end up writing inside the corpus itself.
  outDir <- traverse makeAbsolute (optOutDir opts0)
  filesFrom <- mapM (\f -> if f == "-" then return f else makeAbsolute f) (optFilesFrom opts0)
  let opts = opts0 { optOutDir = outDir, optFilesFrom = filesFrom }
  forM_ (optRoot opts) setCurrentDirectory
  extra <- concat <$> mapM readFileList (optFilesFrom opts)
  let files = optFiles opts ++ extra
  when (null files) $ hPutStrLn stderr "agda-token-oracle: no input files" >> exitFailure
  cwd <- getCurrentDirectory
  forM_ files (processFile cwd (optOutDir opts))
  hFlush stdout

-- | Read a list of paths.  Accepts both NUL-separated (@find -print0@,
-- @xargs -0@) and newline-separated input; blank lines are skipped.
readFileList :: FilePath -> IO [FilePath]
readFileList p = do
  h <- if p == "-" then return stdin else openFile p ReadMode
  hSetEncoding h utf8
  s <- hGetContents' h
  unless (p == "-") (hClose h)
  return [ f | f <- splitOn (\c -> c == '\n' || c == '\0' || c == '\r') s, not (null f) ]
  where
    splitOn q s = case break q s of
      (chunk, [])       -> [chunk]
      (chunk, _ : rest) -> chunk : splitOn q rest

-- | Dump one file, either to stdout or to @outDir/<path>.tokens@.
-- @cwd@ is the corpus root, stripped from any absolute path in a message.
processFile :: FilePath -> Maybe FilePath -> FilePath -> IO ()
processFile cwd mOut path = do
  r <- try (dumpFile path >>= \t@(s, _, _) -> evaluate (length s) >> return t)
  let (body, status, ntok) = case r of
        Right (s, st, n) -> (s, st, n)
        Left (e :: SomeException) ->
          ( unlines [ header path
                    , field ["#error", "Exception", esc (oneLine (redact cwd (show e)))]
                    , field ["#end", "error"]
                    ]
          , "exception", 0 :: Int )
  written <- try $ case mOut of
    Nothing -> putStr body
    Just d  -> do
      let out = d </> path <.> "tokens"
      createDirectoryIfMissing True (takeDirectory out)
      withFile out WriteMode $ \h -> hSetEncoding h utf8 >> hPutStr h body
  case (written :: Either SomeException (), mOut) of
    (Left e, _) -> do
      -- Never let one pathological file take down the whole batch.
      hPutStrLn stderr (path ++ ": " ++ oneLine (show e))
      case mOut of
        Nothing -> return ()
        Just _  -> putStrLn (intercalate "\t" [path, "writefail", "0"])
    (Right (), Nothing) -> return ()
    (Right (), Just _)  -> putStrLn (intercalate "\t" [path, status, show ntok])
  where
    dumpFile f = do
      (res, warns) <- runOracle f
      return (render f res warns)

------------------------------------------------------------------------
-- Running Agda's lexer

runOracle ::
  FilePath -> IO (Either ParseError ([Token], FileType), [ParseWarning])
runOracle path = do
  abspath <- absolute path
  let rf = mkRangeFile abspath Nothing
  runPMIO $ do
    txt <- readFilePM rf
    ((toks, _attrs), ft) <- parseFile False tokensParser rf (TL.unpack txt)
    return (toks, ft)

------------------------------------------------------------------------
-- Rendering

render ::
     FilePath
  -> Either ParseError ([Token], FileType)
  -> [ParseWarning]
  -> (String, String, Int)
render path res warns = case res of
  Left err ->
    ( unlines ([header path] ++ map warnLine warns ++ [errLine err, field ["#end", "error"]])
    , "error", 0 )
  Right (toks, ft) ->
    let ls = concatMap tokenLines toks
        n  = length toks
    in ( unlines ( [ header path
                   , field ["#filetype", show ft] ]
                   ++ ls
                   ++ map warnLine warns
                   ++ [ field ["#end", "ok", show n] ] )
       , "ok", n )

header :: FilePath -> String
header path = unlines' [ field ["#agda-tokens", formatVersion]
                       , field ["#file", esc path] ]
  where unlines' = intercalate "\n"

field :: [String] -> String
field = intercalate "\t"

------------------------------------------------------------------------
-- Tokens

tokenLines :: Token -> [String]
tokenLines = \case
  TokKeyword k i     -> [ field ["kw",  ivl i, show k] ]
  TokId (i, s)       -> [ field ["id",  ivl i, esc s] ]
  TokQId iss         -> [ field (["qid", spanOf (map fst iss)] ++ map part iss) ]
  TokQual clz iss j  -> [ field (["qual", spanOf (j : map fst iss), show clz, ivl j]
                                ++ map part iss) ]
  TokLiteral l       -> [ field (["lit", rng (getRange l)] ++ litFields (rangedThing l)) ]
  TokSymbol s i      -> [ field ["sym", ivl i, show s] ]
  TokString (i, s)   -> [ field ["str", ivl i, esc s] ]
  TokTeX (i, s)      -> [ field ["tex", ivl i, esc s] ]
  TokMarkup (i, s)   -> [ field ["markup", ivl i, esc s] ]
  TokComment (i, s)  -> [ field ["comment", ivl i, esc s] ]
  TokDummy           -> [ field ["dummy", "-"] ]
  TokEOF i           -> [ field ["eof", ivl i] ]
  where
    part (i, s) = ivl i ++ "=" ++ esc s

litFields :: Literal -> [String]
litFields = \case
  LitNat n      -> ["LitNat", show n]
  LitWord64 w   -> ["LitWord64", show w]
  LitFloat d    -> ["LitFloat", pad16 (showHex (castDoubleToWord64 d) "")]
  LitString t   -> ["LitString", esc (TS.unpack t)]
  LitChar c     -> ["LitChar", esc [c]]
  LitQName q    -> ["LitQName", esc (show q)]
  LitMeta _ m   -> ["LitMeta", esc (show m)]
  where pad16 s = replicate (16 - length s) '0' ++ s

------------------------------------------------------------------------
-- Positions and ranges

-- | A position, rendered as @offset:line:column@.  All three count from 1;
-- @offset@ counts /characters/ (Unicode code points), not bytes.
pos :: Position' a -> String
pos p = show (posPos p) ++ ":" ++ show (posLine p) ++ ":" ++ show (posCol p)

-- | An interval, rendered as @start-end@ (end exclusive).
ivl :: Interval' a -> String
ivl i = pos (iStart i) ++ "-" ++ pos (iEnd i)

-- | The convex hull of some intervals.
spanOf :: [Interval' a] -> String
spanOf [] = "-"
spanOf is = pos (iStart (head is)) ++ "-" ++ pos (iEnd (last is))

-- | A 'Range', rendered like an interval; @-@ for the empty range.
rng :: Range' a -> String
rng r = case (rStart r, rEnd r) of
  (Just s, Just e) -> pos s ++ "-" ++ pos e
  _                -> "-"

------------------------------------------------------------------------
-- Errors and warnings

errLine :: ParseError -> String
errLine = \case
  ParseError p _inp prev msg ->
    field ["#error", "ParseError", pos p, esc (oneLine msg), esc prev]
  OverlappingTokensError r ->
    field ["#error", "OverlappingTokensError", rng r]
  InvalidExtensionError f exts ->
    field (["#error", "InvalidExtensionError", esc (show f)] ++ exts)
  ReadFileError _ e ->
    field ["#error", "ReadFileError", esc (oneLine (show e))]

warnLine :: ParseWarning -> String
warnLine = \case
  OverlappingTokensWarning r -> field ["#warn", "OverlappingTokensWarning", rng r]
  MisplacedAttributes r s    -> field ["#warn", "MisplacedAttributes", rng r, esc (oneLine s)]
  UnknownPolarity r s        -> field ["#warn", "UnknownPolarity", rng r, esc (oneLine s)]
  UnknownAttribute r s       -> field ["#warn", "UnknownAttribute", rng r, esc (oneLine s)]
  UnsupportedAttribute r s   -> field ["#warn", "UnsupportedAttribute", rng r, esc (oneLine (fromMaybe "" s))]
  MultipleAttributes r s     -> field ["#warn", "MultipleAttributes", rng r, esc (oneLine (fromMaybe "" s))]
  MismatchedBrackets r b     -> field ["#warn", "MismatchedBrackets", rng r, show b]

-- | Strip the corpus root from a message, so that generated data does not
-- depend on where the corpus happens to live.  (Some exceptions, notably the
-- UTF-8 @DecodingError@, embed the absolute file name in their message.)
redact :: FilePath -> String -> String
redact root = go
  where
    pat = if null root || last root == '/' then root else root ++ "/"
    go [] = []
    go s@(c : cs)
      | not (null pat), pat == take (length pat) s = go (drop (length pat) s)
      | otherwise = c : go cs

oneLine :: String -> String
oneLine = map (\c -> if c == '\n' then ' ' else c) . unwords . words

------------------------------------------------------------------------
-- Escaping

-- | The canonical escaping for payload fields.  Only characters that would
-- break the line-oriented, tab-separated framing (or that cannot be encoded
-- as UTF-8 at all) are escaped, so the output stays readable and diffable;
-- everything else, including all ordinary non-ASCII, is emitted as literal
-- UTF-8.
--
-- > \\        backslash
-- > \n \r \t   newline, carriage return, tab
-- > \xHH      other C0 controls and DEL, two lowercase hex digits
-- > \uHHHH    lone surrogates D800-DFFF, four lowercase hex digits
--
-- Lone surrogates really do occur: Agda's lexer decodes @'\\xD800'@ in a
-- character literal to a 'Char' that has no UTF-8 encoding (see
-- @test/Fail/Issue4999.agda@).
esc :: String -> String
esc = concatMap $ \case
  '\\' -> "\\\\"
  '\n' -> "\\n"
  '\r' -> "\\r"
  '\t' -> "\\t"
  c | ord c < 0x20 || ord c == 0x7f -> hexEsc 'x' 2 (ord c)
    | ord c >= 0xd800 && ord c <= 0xdfff -> hexEsc 'u' 4 (ord c)
    | otherwise -> [c]
  where
    hexEsc tag width n =
      let h = showHex n "" in '\\' : tag : replicate (width - length h) '0' ++ h
