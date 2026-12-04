--
-- INFOB3CC Concurrency
-- Practical 1: IBAN calculator
--
-- https://ics-websites.science.uu.nl/docs/vakken/b3cc/assessment.html
--
module IBAN (

  Mode(..), Config(..),
  count, list, search

) where

import Control.Concurrent
import Crypto.Hash.SHA1
import Data.Atomics                                       ( readForCAS, casIORef, peekTicket )
import Data.IORef
import Data.List                                          ( elemIndex )
import Data.Word
import Data.Maybe                                         ( fromJust )
import System.Environment
import System.IO
import Data.ByteString.Char8                              ( ByteString )
import qualified Data.ByteString                          as B
import qualified Data.ByteString.Char8                    as B8
import Control.Monad (replicateM_, replicateM, forM_, when)


-- -----------------------------------------------------------------------------
-- 0. m-test
-- -----------------------------------------------------------------------------

-- Perform the m-test on 'number'. Use `div` and `mod` to extract digits from
-- the number; do not use `show`, as it is too slow.
mtest :: Int -> Int -> Bool
mtest m number = go number 1 `mod` m == 0
  where
    go 0 _ = 0
    go n c = let digit = n `mod` 10
      in digit * c + go (n `div` 10) (c + 1) 

-- -----------------------------------------------------------------------------
-- 1. Counting mode (3pt)
-- -----------------------------------------------------------------------------

count :: Config -> IO Int
count config = do
    let upper = cfgUpper config
        lower = cfgLower config
        total = upper - lower
        n     = cfgThreads config

    counter <- newIORef (0 :: Int)
    forkThreads n $ \i -> do
      let start = lower + (i * total) `div` n
          end = lower + ((i + 1) * total) `div` n
          result = length [nr | nr <- [start .. end - 1], mtest (cfgModulus config) nr]
      updateCounter counter result

    readIORef counter

  where
    updateCounter ref new' = do
      ticket <- readForCAS ref
      let old = peekTicket ticket
      let new = old + new'
        
      (success, _) <- casIORef ref ticket new
      when (not success) $ updateCounter ref new'

-- -----------------------------------------------------------------------------
-- 2. List mode (3pt)
-- -----------------------------------------------------------------------------

list :: Handle -> Config -> IO ()
list handle config = do
  let upper = cfgUpper config
      lower = cfgLower config
      total = upper - lower
      n     = cfgThreads config

  handleMVar <- newMVar handle
  sequenceMVar <- newMVar (1 :: Int)

  forkThreads n $ \i -> do
    let start = lower + (i * total) `div` n
        end = lower + ((i + 1) * total) `div` n
    
    forM_  [nr | nr <- [start .. end - 1]] $ \nr -> do
      let result = mtest (cfgModulus config) nr
      when result $ do
        handle' <- takeMVar handleMVar
        sequence <- takeMVar sequenceMVar
        hPutStrLn handle' (show sequence ++ " " ++ show nr)
        putMVar sequenceMVar (sequence + 1)
        putMVar handleMVar handle'

-- -----------------------------------------------------------------------------
-- 3. Search mode (4pt)
-- -----------------------------------------------------------------------------

data Queue a = Queue (MVar (List a)) (MVar (List a))
type List a = MVar (Item a)
data Item a = Item a (List a)

newQueue :: IO (Queue a)
newQueue = do
  hole <- newEmptyMVar
  readLock <- newMVar hole
  writeLock <- newMVar hole
  return (Queue readLock writeLock)

enqueue :: Queue a -> a -> IO ()
enqueue (Queue _ writeLock) val = do
  newHole <- newEmptyMVar
  let item = Item val newHole
  oldHole <- takeMVar writeLock
  putMVar oldHole item
  putMVar writeLock newHole

search :: Config -> ByteString -> IO (Maybe Int)
search config query = do

  return (Nothing)


-- -----------------------------------------------------------------------------
-- Starting framework
-- -----------------------------------------------------------------------------

data Mode = Count | List | Search ByteString
  deriving Show

data Config = Config
  { cfgLower   :: !Int
  , cfgUpper   :: !Int
  , cfgModulus :: !Int
  , cfgThreads :: !Int
  }
  deriving Show

-- Evaluates a term, before continuing with the next IO operation.
--
evaluate :: Int -> IO ()
evaluate x = x `seq` return ()

-- Forks 'n' threads. Waits until those threads have finished. Each thread
-- runs the supplied function given its thread ID in the range [0..n).
--
forkThreads :: Int -> (Int -> IO ()) -> IO ()
forkThreads n work = do
  -- Fork the threads and create a list of the MVars which
  -- per thread tell whether the work has finished.
  finishVars <- mapM work' [0 .. n - 1]
  -- Wait on all MVars
  mapM_ takeMVar finishVars
  where
    work' :: Int -> IO (MVar ())
    work' index = do
      var <- newEmptyMVar
      _   <- forkOn index (work index >> putMVar var ())
      return var

-- Checks whether 'value' has the expected hash.
--
checkHash :: ByteString -> String -> Bool
checkHash expected value = expected == hash (B8.pack value)
