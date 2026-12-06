#!/bin/sh

# tests for bit shift operations SHL, SHR and ASHR

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestBitShifts

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c TestBitShifts
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -p TestBitShifts

./TestBitShifts

echo ""
echo "*** Testing Compile-Time Checks ***"

neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestShift.*
  printf '%s\n' "$src" > NegTestShift.mod
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c NegTestShift >/dev/null 2>&1 || true
  if [ -f NegTestShift.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestShift.*
}

check_compile_error "untyped literal rejected" \
  "MODULE NegTestShift; FROM SYSTEM IMPORT SHL; CONST C = SHL(1, 2); BEGIN END NegTestShift."

check_compile_error "3-byte array rejected" \
  "MODULE NegTestShift; FROM SYSTEM IMPORT SHL; TYPE A3 = ARRAY [0..2] OF CHAR; VAR a: A3; BEGIN a := SHL(a, 1) END NegTestShift."

check_compile_error "CARDINAL16 shift count rejected" \
  "MODULE NegTestShift; FROM SYSTEM IMPORT SHL; VAR x: CARDINAL32; s: CARDINAL16; BEGIN x := SHL(x, s) END NegTestShift."

check_compile_error "CARDINAL64 shift count rejected" \
  "MODULE NegTestShift; FROM SYSTEM IMPORT SHR; VAR x: CARDINAL32; s: CARDINAL64; BEGIN x := SHR(x, s) END NegTestShift."

check_compile_error "signed INTEGER shift count rejected" \
  "MODULE NegTestShift; FROM SYSTEM IMPORT ASHR; VAR x: INTEGER32; s: INTEGER32; BEGIN x := ASHR(x, s) END NegTestShift."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF

