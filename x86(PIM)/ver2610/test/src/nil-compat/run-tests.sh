#!/bin/sh

# Test suite for NIL compatibility across all pointer/opaque/address/procedure types

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s *_errors TestNilCompat

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -s OpaqueType
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c OpaqueType
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestNilCompat
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p TestNilCompat

./TestNilCompat

# EOF
