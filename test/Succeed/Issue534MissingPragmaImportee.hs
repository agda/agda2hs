module Issue534MissingPragmaImportee
  (My(..), C(..))
where

data My = MkMy

class C a where
    method :: a

