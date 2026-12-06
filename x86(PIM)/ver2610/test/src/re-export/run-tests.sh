#!/bin/sh

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

cd "$SCRIPT_DIR"

# clean build artifacts
rm -f *.sym *.dep *.o *.s TestReExport

# compile interfaces and implementations
for mod in Fruit Drink Cereal FruitDrinkCereal; do
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -s "$mod"
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c "$mod"
done

# compile and link test program
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -c TestReExport
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$SCRIPT_DIR" -S -p TestReExport

# run test
./TestReExport

# EOF
