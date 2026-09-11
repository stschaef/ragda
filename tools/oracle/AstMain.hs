-- | @agda-ast-oracle@ — the reference /scope-checked abstract syntax/ dumper
-- for the rustagda differential test harness.
--
-- Stage 1 of the harness (@tools/oracle/Main.hs@) compares token streams.
-- This is stage 3: it links against the @Agda@ library and runs the real
-- scope checker — @Agda.Syntax.Translation.ConcreteToAbstract.concreteToAbstract_@
-- on a @TopLevel@, which is the very call @Agda.Interaction.Imports.createInterface@
-- makes — then dumps a canonical, line-oriented view of the resulting
-- @[A.Declaration]@.
--
-- The dump is deliberately /not/ a faithful serialisation of the abstract
-- syntax tree.  It is a __name-resolution table__: for every place in the
-- file where the scope checker resolved something, one line saying where it
-- is, what role it plays, and which fully qualified name it resolved to.
-- That is the property we actually want to test — resolving @f@ to the wrong
-- @M.f@ is invisible in an exit code and invisible in the concrete syntax —
-- and it is robust against the two implementations building slightly
-- different tree shapes around the same resolutions.
--
-- The format is documented in @docs/AST-ORACLE.md@ and is the canonical
-- format @ragda --dump-ast-names@ must reproduce.
--
-- Usage:
--
-- > agda-ast-oracle [--root DIR] [--out-dir DIR] [--include DIR]
-- >                 [--files-from FILE|-] [FILE...]

{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections       #-}

module Main (main) where

import           Control.Exception            (SomeException, evaluate, try)
import           Control.Monad                (forM_, unless, when)
import           Control.Monad.Except         (catchError)
import           Control.Monad.IO.Class       (liftIO)
import           Data.Char                    (ord)
import           Data.IORef
import           Data.List                    (intercalate, isPrefixOf, sort)
import qualified Data.Text.Lazy               as TL
import           Numeric                      (showHex)
import           System.Directory             (createDirectoryIfMissing, getCurrentDirectory,
                                               makeAbsolute, setCurrentDirectory)
import           System.Environment           (getArgs)
import           System.Exit                  (exitFailure, exitSuccess)
import           System.FilePath              (takeDirectory, (<.>), (</>))
import           System.IO

import qualified Agda.Syntax.Abstract         as A
import           Agda.Syntax.Abstract.Name
import           Agda.Syntax.Abstract.Pattern (foldAPattern)
import           Agda.Syntax.Abstract.Views   (KName, declaredNames, foldExpr)
import           Agda.Syntax.Scope.Base       (WithKind (..))
import           Agda.Syntax.Common
import           Agda.Syntax.Common.Pretty    (prettyShow)
import qualified Agda.Syntax.Concrete         as C
import           Agda.Syntax.Position
import qualified Agda.Utils.List1             as List1


import           Agda.Interaction.Imports     (Source (..), parseSource,
                                               setOptionsFromSourcePragmas)
import           Agda.Interaction.Options
import qualified Agda.Syntax.Translation.ConcreteToAbstract as CToA
import           Agda.Syntax.Translation.ConcreteToAbstract (TopLevel (..), TopLevelInfo (..),
                                                            concreteToAbstract_, topLevelModuleName,
                                                            checkAttributes)
import           Agda.TypeChecking.Errors     (renderError)
import           Agda.TypeChecking.Monad
import           Agda.Utils.FileName          (absolute)

import qualified Agda.Version                 as V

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
  , optInclude   :: [FilePath]
  , optFiles     :: [FilePath]
  }

defaultOpts :: Opts
defaultOpts = Opts Nothing Nothing [] [] []

usage :: String
usage = unlines
  [ "agda-ast-oracle — reference Agda scope-checker dumper (format v" ++ formatVersion ++ ")"
  , ""
  , "usage: agda-ast-oracle [OPTIONS] [FILE...]"
  , ""
  , "  --root DIR         chdir to DIR first; all paths are relative to it"
  , "  --include DIR      add DIR to the include path (repeatable); default \".\""
  , "  --out-dir DIR      write DIR/<path>.ast per input, TSV status on stdout"
  , "  --files-from FILE  read NUL- or newline-separated paths from FILE (- = stdin)"
  , "  --version          print the format version and the Agda version"
  , "  --help             this message"
  ]

parseOpts :: [String] -> Opts -> IO Opts
parseOpts [] o = return o { optFiles     = reverse (optFiles o)
                          , optFilesFrom = reverse (optFilesFrom o)
                          , optInclude   = reverse (optInclude o) }
parseOpts (a : as) o = case a of
  "--help"    -> putStr usage >> exitSuccess
  "--version" -> do
    putStrLn ("agda-ast " ++ formatVersion ++ " agda-" ++ V.version)
    exitSuccess
  "--root"       -> next (\v -> o { optRoot = Just v })
  "--out-dir"    -> next (\v -> o { optOutDir = Just v })
  "--include"    -> next (\v -> o { optInclude = v : optInclude o })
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
  -- Resolve everything that is a path into the harness *before* chdir'ing
  -- into the corpus, so a relative --out-dir can never write inside it.
  outDir    <- traverse makeAbsolute (optOutDir opts0)
  filesFrom <- mapM (\f -> if f == "-" then return f else makeAbsolute f) (optFilesFrom opts0)
  let opts = opts0 { optOutDir = outDir, optFilesFrom = filesFrom }
  forM_ (optRoot opts) setCurrentDirectory
  extra <- concat <$> mapM readFileList (optFilesFrom opts)
  let files = optFiles opts ++ extra
  when (null files) $ hPutStrLn stderr "agda-ast-oracle: no input files" >> exitFailure
  cwd <- getCurrentDirectory
  let incs = if null (optInclude opts) then ["."] else optInclude opts
  forM_ files (processFile cwd incs (optOutDir opts))
  hFlush stdout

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

------------------------------------------------------------------------
-- Driving one file

-- | Dump one file, either to stdout or to @outDir/<path>.ast@.
processFile :: FilePath -> [FilePath] -> Maybe FilePath -> FilePath -> IO ()
processFile cwd incs mOut path = do
  r <- try (dumpOne cwd incs path >>= \t@(s, _, _) -> evaluate (length s) >> return t)
  let (body, status, n) = case r of
        Right t -> t
        Left (e :: SomeException) ->
          ( unlines [ header path
                    , field ["#error", "Exception", esc (oneLine (redact cwd (show e)))]
                    , field ["#end", "error"] ]
          , "exception", 0 :: Int )
  written <- try $ case mOut of
    Nothing -> putStr body
    Just d  -> do
      let out = d </> path <.> "ast"
      createDirectoryIfMissing True (takeDirectory out)
      withFile out WriteMode $ \h -> hSetEncoding h utf8 >> hPutStr h body
  case (written :: Either SomeException (), mOut) of
    (Left e, _) -> do
      hPutStrLn stderr (path ++ ": " ++ oneLine (show e))
      forM_ mOut $ \_ -> putStrLn (intercalate "\t" [path, "writefail", "0"])
    (Right (), Nothing) -> return ()
    (Right (), Just _)  -> putStrLn (intercalate "\t" [path, status, show n])

-- | Scope check one file in a fresh 'TCState' and render the dump.
--
-- A fresh state per file is deliberate: sharing one would let the visited
-- modules of one test leak into the next, and the whole point of the oracle
-- is that its answer for a file does not depend on what came before it.  The
-- /on-disk/ interface cache is still shared, which is where the speed comes
-- from.
dumpOne :: FilePath -> [FilePath] -> FilePath -> IO (String, String, Int)
dumpOne cwd incs path = do
  sink <- newIORef Nothing
  r <- runTCMSafely $ do
         setCommandLineOptions (oracleOptions incs)
         (do abs' <- liftIO (absolute path)
             sf   <- srcFromPath abs'
             src  <- parseSource sf
             setOptionsFromSourcePragmas True src
             checkAttributes (srcAttributes src)
             info <- concreteToAbstract_ $
                       TopLevel (srcOrigin src) (srcModuleName src)
                                (C.modDecls (srcModule src))
             let recs = records (topLevelDecls info)
             liftIO $ writeIORef sink $ Just $ Right
               ( prettyShow (srcModuleName src)
               , prettyShow (CToA.topLevelModuleName info)
               , recs ))
           `catchError` \e -> do
             msg <- renderError e
             liftIO $ writeIORef sink $ Just $ Left (errClass e, msg)
  outcome <- readIORef sink
  return $ case (r, outcome) of
    (_, Just (Right (top, m, recs))) ->
      ( unlines ( [ header path
                  , field ["#top", esc top]
                  , field ["#module", esc m] ]
                  ++ map render recs
                  ++ [ field ["#end", "ok", show (length recs)] ] )
      , "ok", length recs )
    (_, Just (Left (cls, msg))) ->
      ( unlines [ header path
                , field ["#error", cls, esc (oneLine (redact cwd msg))]
                , field ["#end", "error"] ]
      , "error", 0 )
    (Left e, Nothing) ->
      ( unlines [ header path
                , field ["#error", "Fatal", esc (oneLine (redact cwd (show e)))]
                , field ["#end", "error"] ]
      , "error", 0 )
    (Right (), Nothing) ->
      ( unlines [ header path
                , field ["#error", "Fatal", esc "no result"]
                , field ["#end", "error"] ]
      , "error", 0 )

-- | @runTCMTop@ that hands back the error instead of throwing.
runTCMSafely :: TCM () -> IO (Either TCErr ())
runTCMSafely m = runTCMTop (Right <$> m) `catchAny` (return . Left)
  where
    catchAny :: IO a -> (SomeException -> IO a) -> IO a
    catchAny a h = either h return =<< try a

-- | A coarse classification of a 'TCErr', so the harness can group failures
-- without depending on message wording.
errClass :: TCErr -> String
errClass = \case
  TypeError{}        -> "TypeError"

  IOException{}      -> "IOException"
  PatternErr{}       -> "PatternErr"
  ParserError{}      -> "ParserError"
  GenericException{} -> "GenericException"

-- | The options the oracle runs under.
--
-- @--no-libraries@ (every upstream suite passes it) and
-- @--only-scope-checking@ (we never want the main file type checked; imports
-- still are, because that is the only way Agda produces their scopes).
-- Interfaces are *not* ignored: the on-disk cache is what makes a corpus
-- sweep finish, and an interface cannot change a scope.
oracleOptions :: [FilePath] -> CommandLineOptions
oracleOptions incs = defaultOptions
  { optIncludePaths      = incs
  , optUseLibs           = False
  , optOnlyScopeChecking = True
  , optIgnoreInterfaces  = False
  , optTraceImports      = 0
  }

------------------------------------------------------------------------
-- The records

-- | One line of the dump, before rendering.  Kept split so the harness can
-- key on @(kind, range)@ and diff the payload.
data Rec = Rec
  { recKind   :: String   -- ^ @decl@, @def@, @ref@ or @pat@
  , recRange  :: String   -- ^ @off:line:col-off:line:col@, or @-@
  , recRole   :: String   -- ^ constructor name / role
  , recTarget :: String   -- ^ the resolved name, already escaped
  }

render :: Rec -> String
render (Rec k r o t) = field [k, r, o, t]

-- | Every record of a scope-checked file, sorted.
--
-- Sorting is a canonicalisation: nothing upstream fixes the order in which a
-- traversal reaches two unrelated declarations, and the harness compares
-- multisets anyway, so emitting a stable sorted list keeps the dumps
-- diffable by eye.
records :: [A.Declaration] -> [Rec]
records ds = sort' (declRecs ds ++ defRecs ds ++ refRecs ds ++ patRecs ds)
  where sort' = map snd . sort . map (\r -> (render r, r))

------------------------------------------------------------------------
-- decl: the declaration skeleton

-- | The declaration tree, pre-order, one line per declaration.
--
-- @ScopedDecl@ and @Mutual@ are seen through: neither is something a user
-- wrote.  @ScopedDecl@ is inserted by @scopeCheckDeclarations@ around every
-- block to record the scope, and the nicifier puts /every/ definition in a
-- @Mutual@ block whether or not the user wrote one (with a @Range.None@ of
-- its own).  Everything else, including @Section@, gets exactly one line,
-- and a section's children follow it.
declRecs :: [A.Declaration] -> [Rec]
declRecs = concatMap go
  where
    go :: A.Declaration -> [Rec]
    go = \case
      A.ScopedDecl _ ds -> concatMap go ds
      A.Mutual _ ds     -> concatMap go ds
      d ->
        Rec "decl" (rng (getRange d)) (declHead d) (esc (declName d))
        : concatMap go (declChildren d)

    declChildren = \case
      A.Section _ _ _ _ ds  -> ds
      A.RecDef _ _ _ _ _ _ _ _ ds -> ds
      A.DataDef _ _ _ _ ds  -> ds
      _                     -> []

declHead :: A.Declaration -> String
declHead = \case
  A.Axiom{}        -> "Axiom"
  A.Generalize{}   -> "Generalize"
  A.Field{}        -> "Field"
  A.Primitive{}    -> "Primitive"
  A.Mutual{}       -> "Mutual"
  A.Section{}      -> "Section"
  A.Apply{}        -> "Apply"
  A.Import{}       -> "Import"
  A.Pragma{}       -> "Pragma"
  A.Open{}         -> "Open"
  A.FunDef{}       -> "FunDef"
  A.DataSig{}      -> "DataSig"
  A.DataDef{}      -> "DataDef"
  A.RecSig{}       -> "RecSig"
  A.RecDef{}       -> "RecDef"
  A.PatternSynDef{}-> "PatternSynDef"
  A.UnquoteDecl{}  -> "UnquoteDecl"
  A.UnquoteDef{}   -> "UnquoteDef"
  A.UnquoteData{}  -> "UnquoteData"
  A.ScopedDecl{}   -> "ScopedDecl"
  A.UnfoldingDecl{}-> "UnfoldingDecl"

-- | The name a declaration introduces, fully qualified, or @""@.
declName :: A.Declaration -> String
declName = \case
  A.Axiom _ _ _ _ q _      -> prettyShow q
  A.Generalize _ _ _ q _   -> prettyShow q
  A.Field _ q _            -> prettyShow q
  A.Primitive _ q _        -> prettyShow q
  A.Section _ _ m _ _      -> prettyShow m
  A.Apply _ _ m _ _ _      -> prettyShow m
  A.Import _ m _           -> prettyShow m
  A.Open _ m _             -> prettyShow m
  A.FunDef _ q _           -> prettyShow q
  A.DataSig _ _ q _ _      -> prettyShow q
  A.DataDef _ q _ _ _      -> prettyShow q
  A.RecSig _ _ q _ _       -> prettyShow q
  A.RecDef _ q _ _ _ _ _ _ _ -> prettyShow q
  A.PatternSynDef q _ _    -> prettyShow q
  A.UnquoteData _ d _ _ cs _ -> unwords (map prettyShow (d : cs))
  A.UnquoteDecl _ _ qs _   -> unwords (map prettyShow qs)
  A.UnquoteDef _ qs _      -> unwords (map prettyShow qs)
  A.UnfoldingDecl _ qs     -> unwords (map prettyShow qs)
  A.Pragma{}               -> ""
  A.Mutual{}               -> ""
  A.ScopedDecl{}           -> ""

------------------------------------------------------------------------
-- def: every name the file declares

-- | @Agda.Syntax.Abstract.Views.declaredNames@, verbatim.
--
-- Documented there to include local modules and @where@ clauses and to
-- exclude @open public@, @let@, with-function names and extended lambdas.
-- We inherit that contract rather than inventing one, because the Rust port
-- has the same function and the two must agree on the boundary.
defRecs :: [A.Declaration] -> [Rec]
defRecs ds =
  [ Rec "def" (rng (getRange q)) (show k) (esc (prettyShow q))
  | WithKind k q <- (declaredNames ds :: [KName]) ]

------------------------------------------------------------------------
-- ref: every name occurrence in an expression

-- | @foldExpr@ over the declarations, keeping the name-carrying nodes.
--
-- @foldExpr@ visits every sub-expression of every declaration exactly once,
-- including the expressions inside patterns, clauses and @where@ blocks, so
-- this is a complete census of expression-position name occurrences.
refRecs :: [A.Declaration] -> [Rec]
refRecs ds = foldExpr f ds
  where
    f :: A.Expr -> [Rec]
    f = \case
      A.Var x            -> [ Rec "ref" (rng (getRange x)) "Var" (esc (var x)) ]
      A.Def' q s         -> [ Rec "ref" (rng (getRange q)) "Def" (esc (prettyShow q ++ suffix s)) ]
      A.Proj _ a         -> [ Rec "ref" (rng (getRange a)) "Proj" (esc (amb a)) ]
      A.Con a            -> [ Rec "ref" (rng (getRange a)) "Con" (esc (amb a)) ]
      A.PatternSyn a     -> [ Rec "ref" (rng (getRange a)) "PatternSyn" (esc (amb a)) ]
      A.Macro q          -> [ Rec "ref" (rng (getRange q)) "Macro" (esc (prettyShow q)) ]
      A.Qualified m _    -> [ Rec "ref" (rng (getRange m)) "QualifiedModule" (esc (prettyShow m)) ]
      A.Generalized qs _ -> [ Rec "ref" (rng (getRange q)) "Generalized" (esc (prettyShow q))
                            | q <- sort (List1.toList (List1.fromList (foldr (:) [] qs))) ]
      _                  -> []

    suffix = \case
      NoSuffix -> ""
      Suffix n -> "^" ++ show n

------------------------------------------------------------------------
-- pat: every name occurrence in a pattern

-- | Patterns are not reachable through @foldExpr@ (its @Pattern'@ instance
-- only recurses into the dot-pattern /expressions/), so this is an explicit
-- descent.  It visits each pattern exactly once:
--
-- * the declaration tree is walked without ever entering an expression;
-- * extended lambdas — the only patterns that live inside an expression —
--   are collected in a separate @foldExpr@ pass, which reaches every
--   @ExtendedLam@ node in the file exactly once.
--
-- The two passes are therefore disjoint and together exhaustive.
patRecs :: [A.Declaration] -> [Rec]
patRecs ds = concatMap decl ds ++ foldExpr extLam ds
  where
    extLam :: A.Expr -> [Rec]
    extLam = \case
      A.ExtendedLam _ _ _ _ cls -> concatMap clause (List1.toList cls)
      _                         -> []

    decl :: A.Declaration -> [Rec]
    decl = \case
      A.ScopedDecl _ ds'          -> concatMap decl ds'
      A.Mutual _ ds'              -> concatMap decl ds'
      A.Section _ _ _ _ ds'       -> concatMap decl ds'
      A.RecDef _ _ _ _ _ _ _ _ ds'-> concatMap decl ds'
      A.DataDef _ _ _ _ ds'       -> concatMap decl ds'
      A.FunDef _ _ cls            -> concatMap clause cls
      A.PatternSynDef _ _ p       -> pat p
      _                           -> []

    clause :: A.Clause -> [Rec]
    clause (A.Clause lhs _ rhs wh _) = lhsRecs lhs ++ rhsRecs rhs ++ whereRecs wh

    whereRecs (A.WhereDecls _ _ md) = maybe [] decl md

    rhsRecs = \case
      A.RHS{}                    -> []
      A.AbsurdRHS                -> []
      A.WithRHS _ _ cls          -> concatMap clause (List1.toList cls)
      A.RewriteRHS eqs _ rhs wh  -> concatMap eqn eqs ++ rhsRecs rhs ++ whereRecs wh

    eqn = \case
      Rewrite{}     -> []
      Invert _ nps  -> concat [ pat p | n <- List1.toList nps, let (p, _) = namedThing n ]
      LeftLet pes   -> concat [ pat p | (p, _) <- List1.toList pes ]

    lhsRecs (A.LHS _ core) = lhsCore core

    lhsCore = \case
      A.LHSHead q ps      -> Rec "pat" (rng (getRange q)) "LHSHead" (esc (prettyShow q))
                             : concatMap (pat . namedArg) ps
      A.LHSProj a f ps    -> Rec "pat" (rng (getRange a)) "LHSProj" (esc (amb a))
                             : lhsCore (namedArg f) ++ concatMap (pat . namedArg) ps
      A.LHSWith h wps ps  -> lhsCore h
                             ++ concatMap (pat . unArg) (List1.toList wps)
                             ++ concatMap (pat . namedArg) ps

    pat :: A.Pattern' e -> [Rec]
    pat = foldAPattern one

    one :: A.Pattern' e -> [Rec]
    one = \case
      A.VarP b          -> [ Rec "pat" (rng (getRange b)) "VarP" (esc (var (unBind b))) ]
      A.ConP _ a _      -> [ Rec "pat" (rng (getRange a)) "ConP" (esc (amb a)) ]
      A.ProjP _ _ a     -> [ Rec "pat" (rng (getRange a)) "ProjP" (esc (amb a)) ]
      A.DefP _ a _      -> [ Rec "pat" (rng (getRange a)) "DefP" (esc (amb a)) ]
      A.AsP _ b _       -> [ Rec "pat" (rng (getRange b)) "AsP" (esc (var (unBind b))) ]
      A.PatternSynP _ a _ -> [ Rec "pat" (rng (getRange a)) "PatternSynP" (esc (amb a)) ]
      _                 -> []

------------------------------------------------------------------------
-- Rendering names

-- | A local variable: its concrete spelling and its binding site.
--
-- A bound variable is an abstract 'Name', not a 'QName', so there is nothing
-- qualified to print; two distinct @x@s are told apart by their 'NameId',
-- which is an allocation counter and so cannot be compared across
-- implementations.  The binding site is the same discriminator expressed in
-- source coordinates, which can.
var :: Name -> String
var x = prettyShow x ++ "@" ++ rng (nameBindingSite x)

-- | An 'AmbiguousQName', alternatives sorted.
--
-- The underlying container is a @Map1 NameId@, so upstream's order is by
-- 'NameId' — an allocation counter.  Sorting by printed name is the only
-- order both implementations can agree on.
amb :: AmbiguousQName -> String
amb a = intercalate "|" (sort (map prettyShow (List1.toList (getAmbiguous a))))

------------------------------------------------------------------------
-- Framing, positions, escaping
-- (identical to tools/oracle/Main.hs; kept local so the two oracles can be
-- built independently)

header :: FilePath -> String
header path = intercalate "\n"
  [ field ["#agda-ast", formatVersion]
  , field ["#file", esc path] ]

field :: [String] -> String
field = intercalate "\t"

pos :: Position' a -> String
pos p = show (posPos p) ++ ":" ++ show (posLine p) ++ ":" ++ show (posCol p)

-- | A 'Range', rendered as @start-end@ with @end@ exclusive; @-@ if absent.
rng :: Range' a -> String
rng r = case (rStart r, rEnd r) of
  (Just s, Just e) -> pos s ++ "-" ++ pos e
  _                -> "-"

redact :: FilePath -> String -> String
redact root = go
  where
    pat' = if null root || last root == '/' then root else root ++ "/"
    go [] = []
    go s@(c : cs)
      | not (null pat'), pat' == take (length pat') s = go (drop (length pat') s)
      | otherwise = c : go cs

oneLine :: String -> String
oneLine = map (\c -> if c == '\n' then ' ' else c) . unwords . words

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

-- Silence -Wunused-imports for the lazy-text import used only by parseSource's
-- signature in older trees.
_unusedTL :: TL.Text -> TL.Text
_unusedTL = id
