#!/bin/sh

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
MOCKA="$REPO_ROOT/devtools/mocka32"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestTypeConversions

"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -S -c TestTypeConversions
"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -p TestTypeConversions

./TestTypeConversions

# EOF
