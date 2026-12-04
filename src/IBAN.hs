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
import Data.Maybe                                         ( fromJust, isJust )
import System.Environment
import System.IO
import Data.ByteString.Char8                              ( ByteString )
import qualified Data.ByteString                          as B
import qualified Data.ByteString.Char8                    as B8
import Control.Monad (replicateM_, replicateM, forM_, when, unless)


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
      unless success $ updateCounter ref new'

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

data Queue a = Queue 
  (MVar (List a)) -- front
  (MVar (List a)) -- rear
type List a = MVar (Item a)
data Item a = Item a (List a)

newQueue :: IO (Queue a)
newQueue = do
  -- initialize empty queue (renamed read-/writeLock for more clarity)
  emptySlot <- newEmptyMVar
  front <- newMVar emptySlot
  rear <- newMVar emptySlot
  return (Queue front rear)

enqueue :: Queue a -> a -> IO ()
enqueue (Queue _ rear) val =
  modifyMVar_ rear $ \oldSlot -> do
    newSlot <- newEmptyMVar -- create new empty slot at rear
    putMVar oldSlot (Item val newSlot) -- insert new item
    return newSlot

dequeue :: Queue a -> IO a
dequeue (Queue front _) = 
  modifyMVar front $ \currentSlot -> do
    Item value nextSlot <- readMVar currentSlot -- get item
    return (nextSlot, value) -- pop item

-- describes
cutoff :: Int
cutoff = 500

search :: Config -> ByteString -> IO (Maybe Int)
search config query = do
  -- create new queue and set up with lower and upper bounds
  queue <- newQueue

  -- the queue holds Maybe (Int, Int), which are work items. enqueuuing Nothing
  -- will stop the worker loop 
  enqueue queue $ (Just (cfgLower config, cfgUpper config))

  -- setup result shared variable and pending shared variable
  result <- newEmptyMVar
  pending <- newMVar (1 :: Int) -- amount of jobs that aren't finished yet
  forkThreads (cfgThreads config) $ \_ -> worker queue result pending -- start each worker loop
  takeMVar result -- return result

  where
    worker queue result pending = do
      -- get a j*b
      job <- dequeue queue
      done <- isJust <$> tryReadMVar result

      case job of
        Just (start, end) | not done -> do
          -- limit chunks to cutoff or end of range
          let chunkEnd = min end (start + cutoff)
          
          -- split remainder into two chunks and enqueue the work
          when (chunkEnd < end) $ do
            let mid = (chunkEnd + end) `div` 2
            modifyMVar_ pending (return . (+2))
            enqueue queue (Just (chunkEnd, mid))
            enqueue queue (Just (mid, end))
          
          searchRange start chunkEnd result

          -- check if anything was found and lower remaining jobs
          found <- tryReadMVar result
          remaining <- modifyMVar pending $ \n -> return (n-1, n-1)

          -- stop if account number is found or no jobs are remaining
          -- otherwise keep worker loop alive
          if isJust found || remaining == 0
            then do
              _ <- tryPutMVar result Nothing
              enqueue queue Nothing
            else worker queue result pending
        
        -- if job was either the stop signal or if result is found,
        -- stop and re-enqueue the stop signal
        _ -> enqueue queue Nothing 

    -- simple recursive loop for checking if account number is correct
    -- while checking if a different worker found the correct number
    searchRange start end result = go start
      where
        go n = when (n < end) $ do
          done <- isJust <$> tryReadMVar result
          unless done $
            if mtest (cfgModulus config) n && checkHash query (show n)
              then do
                _ <- tryPutMVar result (Just n)
                return ()
              else go (n + 1)

      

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
