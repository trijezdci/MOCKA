#!/bin/sh

# Test suite for DEFINITION MODULE ... PRIVATE TO ... access control

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

# clean build artifacts
rm -f *.sym *.dep *.o *.s *_errors ClientMod

# Test 1: compile private module and permitted client
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -s PrivateAPI
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c PrivateAPI
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c ClientMod
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p ClientMod
./ClientMod
echo ""

# Test 2: unauthorized client import must fail
echo "*** Private Module Unauthorized Import Test ***"
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c UnauthImport >/dev/null 2>&1 || true

if [ ! -f UnauthImport.o ] && [ -f UnauthImport.mod_errors ] && \
   grep -q "module 'PrivateAPI' is private" UnauthImport.mod_errors; then
  echo " passed."
else
  echo " failed."
  [ -f UnauthImport.mod_errors ] && cat UnauthImport.mod_errors
  exit 1
fi

# EOF
