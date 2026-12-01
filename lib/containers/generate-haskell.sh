#!/bin/sh
ROOT=Containers.agda
AGDA2HS_DEFAULT="cabal run agda2hs --"
AGDA2HS=${AGDA2HS:-"${AGDA2HS_DEFAULT}"}
${AGDA2HS} \
    --no-default-libraries \
    --library-file ./agda2hs-libraries \
    -o ./haskell/ \
    ./agda/${ROOT}
