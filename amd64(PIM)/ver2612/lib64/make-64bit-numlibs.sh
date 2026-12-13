#!/bin/sh

# build script for 64-bit numeric libraries (AMD64)

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
RTS_DIR="$REPO_ROOT/m2rts"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$SCRIPT_DIR"

# modules in dependency order
MODULES="NumStatus CardinalMath LongCardMath NumStatusIO CardinalIO LongCardIO CARD64 Card64IO INT64 Int64IO"

cd "$LIB64_DIR"

echo "*** compiling with $("$DEVTOOLS_DIR/mocka64" -version) ***"

# clean
for mod in $MODULES; do
  rm -f "$mod.sym" "$mod.dep" "$mod.o" "$mod.s"
done

# compile interfaces
for mod in $MODULES; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -s "$mod"
done

# compile implementations
for mod in $MODULES; do
  echo "*** compiling $mod.mod ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -S -c "$mod"
done

# EOF
