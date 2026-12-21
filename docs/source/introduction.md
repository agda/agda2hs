# Introduction

## Getting Started

### Requirements

- [Haskell programming language](https://www.haskell.org)
- [Haskell Cabal](https://www.haskell.org/cabal/)
- [Agda programming language](https://github.com/agda/agda)
  - version >= 2.9.0 && < 2.10
- [Agda standard library](https://github.com/agda/agda-stdlib)
- Agda library `agda2hs-base`
  - this Agda library is included in the `agda2hs` repository; see
    [`base.agda-lib`](https://github.com/agda/agda2hs/blob/master/lib/base/base.agda-lib)
  - you can navigate the library in [HTML format](https://agda.github.io/agda2hs/lib/),
    along with a comprehensive [test suite](https://agda.github.io/agda2hs/test/)

### Installation with Cabal

agda2hs is released [on Hackage](https://hackage.haskell.org/package/agda2hs),
and can be installed with Cabal:

```sh
cabal install agda2hs
```

Once installed, the agda2hs prelude bundled with agda2hs
can be registered in the Agda config using the `agda2hs locate` command:

```sh
agda2hs locate >> ~/.config/agda/libraries-2.9.0
```

where `~/.config/agda` is the Agda configuration directory and `2.9.0`
is the Agda version. These values can be obtained from agda2hs itself:

```sh
agda2hs locate >> "$(agda2hs --print-agda-app-dir)/libraries-$(agda2hs --numeric-version)"
```

Optionally, the `base.agda-lib` library can also be added as a default global import:

```sh
echo agda2hs-base >> ~/.config/agda/defaults-2.9.0
```

### Manual installation

Let `DIR` be the directory in which you start running these shell commands.
```sh
# clone the repository locally
git clone git@github.com:agda/agda2hs.git

# build agda2hs with cabal
cd agda2hs
cabal install

# register the base Agda library
echo $(pwd)/lib/base/base.agda-lib >> ~/.config/agda/libraries
# register the base Agda library as a default
echo agda2hs-base >> ~/.config/agda/defaults
```

### Running `agda2hs`

To run agda2hs, run
```
agda2hs <path>/<name>.agda [-o <outputDir>]
```
which, for all dependencies of that Agda file, compiles and writes
```
[<outputDir>/]<modulePath>.hs
```

### Using agda2hs with Stack

You can use agda2hs with the [Haskell
Stack](https://docs.haskellstack.org/en/stable/) tool.

TODO: integrate agda2hs as a preprocessor for stack

### Creating an Agda2Hs project

All agda2hs projects should have a dependency on the `agda2hs-base` library provided by
Agda, and can also optionally depend on the `agda2hs-containers` library. Using Agda's
standard library with agda2hs is not supported.

All agda2hs projects should enable the `--erasure` and `--sized-types` options
of Agda. It is also recommended to enable the `--no-projection-like` flag since
otherwise functions might get inlined inadvertently.
