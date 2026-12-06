#!/bin/sh

# Test suite for open ARRAY OF CHAR parameter assignment

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

# clean build artifacts
rm -f *.sym *.dep *.o *.s *_errors TestOpenAOCAssign

# compile and link test program
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestOpenAOCAssign
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p TestOpenAOCAssign

# run test
./TestOpenAOCAssign

# EOF
