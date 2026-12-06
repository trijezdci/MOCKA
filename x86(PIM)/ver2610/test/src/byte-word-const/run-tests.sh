#!/bin/sh

# tests for constant assignment to BYTE and WORD

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestByteWordConst

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c TestByteWordConst
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -p TestByteWordConst

./TestByteWordConst

echo ""
echo "*** Testing Compile-Time Checks ***"

neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestBW.*
  printf '%s\n' "$src" > NegTestBW.mod
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c NegTestBW >/dev/null 2>&1 || true
  if [ -f NegTestBW.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestBW.*
}

check_compile_error "negative constant rejected for BYTE (-1)" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT BYTE; VAR b: BYTE; BEGIN b := -1 END NegTestBW."

check_compile_error "overflowing constant rejected for BYTE (256)" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT BYTE; VAR b: BYTE; BEGIN b := 256 END NegTestBW."

check_compile_error "negative constant rejected for WORD (-1)" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT WORD; VAR w: WORD; BEGIN w := -1 END NegTestBW."

check_compile_error "overflowing constant rejected for WORD (256)" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT WORD; VAR w: WORD; BEGIN w := 256 END NegTestBW."

check_compile_error "runtime INTEGER variable rejected for BYTE" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT BYTE; VAR b: BYTE; i: INTEGER; BEGIN i := 1; b := i END NegTestBW."

check_compile_error "runtime INTEGER variable rejected for WORD" \
  "MODULE NegTestBW; FROM SYSTEM IMPORT WORD; VAR w: WORD; i: INTEGER; BEGIN i := 1; w := i END NegTestBW."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF
