module Issue534ImportedInstanceImportee
  (My(..), C(..))
where

data My = MkMy

class C a where
    method :: a

instance C My where
    method = MkMy

