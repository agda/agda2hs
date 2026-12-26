.PHONY : build install agda repl libHtml testContainers test succeed fail warn custom golden golden-succeed golden-fail golden-warn golden-custom clean docs fixWhitespace checkWhitespace format checkFormat have-bin-%

FILES = $(shell find src -type f)
CABAL ?= cabal
STYLISH_BIN = stylish-haskell
STYLISH_FILES = $(shell find src -name '*.hs') test/Main.hs

build :
	cabal build

install :
	cabal install --overwrite-policy=always

agda :
	cabal install Agda --program-suffix=-erased --overwrite-policy=always

repl :
	cabal repl

libHtml :
	cabal run agda2hs -- --html --include-path lib/base lib/base/Haskell/Prelude.agda
	cp html/Haskell.Prelude.html html/index.html

testContainers:
	cd ./lib/containers && ./generate-haskell.sh && cabal build containers-prop

# Run all tests
test : checkWhitespace checkFormat test-on-CI

# Run all tests except for fix-whitespace
test-on-CI : succeed fail warn custom testContainers

# Run tests in parallel, one per processor by default. Override with e.g.
#   make PARALLEL_TESTS=4 test
PARALLEL_TESTS ?= $(shell getconf _NPROCESSORS_ONLN)
TEST_JOBS = -j$(PARALLEL_TESTS)

# The trailing dot in the test patterns selects a test group exactly, so that
# e.g. a "SucceedFoo" test in another group is not matched. --no-create makes
# missing goldens fail validation.

# Run only successful tests
succeed :
	cabal test agda2hs-test --test-options='-p Succeed. --no-create $(TEST_JOBS)'

# Run only failing tests
fail :
	cabal test agda2hs-test --test-options='-p Fail. --no-create $(TEST_JOBS)'

# Run only warning tests
warn :
	cabal test agda2hs-test --test-options='-p Warn. --no-create $(TEST_JOBS)'

# Run only custom tests
custom :
	cabal test agda2hs-test --test-options='-p Custom. --no-create $(TEST_JOBS)'

# Update all golden values
golden : golden-succeed golden-fail golden-warn golden-custom

# Update golden values for successful tests
golden-succeed :
	cabal test agda2hs-test --test-options='-p Succeed. --accept $(TEST_JOBS)'

# Update golden values for failing tests
golden-fail :
	cabal test agda2hs-test --test-options='-p Fail. --accept $(TEST_JOBS)'

# Update golden values for warning tests
golden-warn :
	cabal test agda2hs-test --test-options='-p Warn. --accept $(TEST_JOBS)'

# Update golden values for custom tests
golden-custom :
	cabal test agda2hs-test --test-options='-p Custom. --accept $(TEST_JOBS)'

clean :
	cabal clean
	rm -rf test/_build/

docs :
	make -C docs html

FIXW_BIN = fix-whitespace

## Fix the whitespace issue.
fixWhitespace : have-bin-$(FIXW_BIN) fix-whitespace.yaml
	$(FIXW_BIN)

## Check the whitespace issue without fixing it.
checkWhitespace : have-bin-$(FIXW_BIN) fix-whitespace.yaml
	$(FIXW_BIN) --check

## Format imports in the hand-written Haskell sources.
format : have-bin-$(STYLISH_BIN) .stylish-haskell.yaml
	$(STYLISH_BIN) --config .stylish-haskell.yaml --inplace $(STYLISH_FILES)

## Check import formatting without modifying files.
checkFormat : have-bin-$(STYLISH_BIN) .stylish-haskell.yaml
	@set -e; for f in $(STYLISH_FILES); do \
		$(STYLISH_BIN) --config .stylish-haskell.yaml "$$f" | diff -u "$$f" -; \
	done

## Installing binaries for developer services
have-bin-% :
	@($* --help > /dev/null) || $(CABAL) install --ignore-project $*
