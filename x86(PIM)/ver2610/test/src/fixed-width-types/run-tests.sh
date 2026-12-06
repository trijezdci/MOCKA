#!/bin/sh

# Tests for pervasive CARDINAL16, CARDINAL32, INTEGER16 and INTEGER32 types

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s *_errors TestFixedWidthTypes

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestFixedWidthTypes
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p TestFixedWidthTypes

./TestFixedWidthTypes

# EOF
