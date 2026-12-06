#!/bin/sh

# tests for casting CHAR and BOOLEAN to BYTE and WORD

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestByteWordCast

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c TestByteWordCast
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -p TestByteWordCast

./TestByteWordCast

echo ""
echo "*** Testing Compile-Time Checks ***"

neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestBWCast.*
  printf '%s\n' "$src" > NegTestBWCast.mod
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c NegTestBWCast >/dev/null 2>&1 || true
  if [ -f NegTestBWCast.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestBWCast.*
}

check_compile_error "mismatched size cast to BYTE rejected (CARDINAL16)" \
  "MODULE NegTestBWCast; FROM SYSTEM IMPORT BYTE, CAST; CONST C = CAST(BYTE, VAL(CARDINAL16, 1)); BEGIN END NegTestBWCast."

check_compile_error "mismatched size cast to WORD rejected (CARDINAL32)" \
  "MODULE NegTestBWCast; FROM SYSTEM IMPORT WORD, CAST; VAR w: WORD; x: CARDINAL32; BEGIN w := CAST(WORD, x) END NegTestBWCast."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF
