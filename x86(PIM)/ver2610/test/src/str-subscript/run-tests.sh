#!/bin/sh

# Test suite for string constant subscripting (compile-time, runtime, and bounds checks)

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

# clean build artifacts
rm -f *.sym *.dep *.o *.s *_errors TestStrSubscript

# Test 1: compile-time and runtime string constant subscripting
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestStrSubscript
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p TestStrSubscript
./TestStrSubscript
echo ""

# Test 2: compile-time out-of-bounds subscripts (expected compile errors)
echo "*** String Constant Subscript Out of Bounds Test ***"
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestStrBounds >/dev/null 2>&1 || true

if [ ! -f TestStrBounds.o ] && [ -f TestStrBounds.mod_errors ] && \
   grep -q "subscript out of range ( < lower bound )" TestStrBounds.mod_errors && \
   grep -q "subscript out of range ( > upper bound )" TestStrBounds.mod_errors; then
  echo " passed."
else
  echo " FAILED."
  [ -f TestStrBounds.mod_errors ] && cat TestStrBounds.mod_errors
  exit 1
fi

# EOF
