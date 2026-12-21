{-# LANGUAGE TypeOperators #-}
module RewriteTypeOperator
  (testFun)
where

import Data.Type.Equality (type (:~:))

testFun :: (:~:) Bool Bool -> (:~:) Bool Bool
testFun x = x

