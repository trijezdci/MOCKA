#!/bin/sh

# tests for bitwise operations BWAND, BWOR and BWNOT

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestBitOps

"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c TestBitOps
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -p TestBitOps

./TestBitOps

echo ""
echo "*** Testing Compile-Time Checks ***"

neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestBitOp.*
  printf '%s\n' "$src" > NegTestBitOp.mod
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c NegTestBitOp >/dev/null 2>&1 || true
  if [ -f NegTestBitOp.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestBitOp.*
}

check_compile_error "untyped literal 1st operand rejected in CONST" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWAND; CONST C = BWAND(1, 2); BEGIN END NegTestBitOp."

check_compile_error "constant 1st operand rejected at runtime" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWAND; CONST K = VAL(CARDINAL32, 3); VAR x: CARDINAL32; BEGIN x := BWAND(K, 1) END NegTestBitOp."

check_compile_error "constant operand rejected in runtime BWNOT" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWNOT; CONST K = VAL(CARDINAL32, 3); VAR x: CARDINAL32; BEGIN x := BWNOT(K) END NegTestBitOp."

check_compile_error "3-byte array rejected" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWNOT; TYPE A3 = ARRAY [0..2] OF CHAR; VAR a: A3; BEGIN a := BWNOT(a) END NegTestBitOp."

check_compile_error "mismatched concrete types rejected (BYTE vs CHAR)" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BYTE, BWAND; VAR x: BYTE; y: CHAR; BEGIN x := BWAND(x, y) END NegTestBitOp."

check_compile_error "mismatched concrete types rejected (CARDINAL32 vs INTEGER32)" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWAND; VAR x: CARDINAL32; y: INTEGER32; BEGIN x := BWAND(x, y) END NegTestBitOp."

check_compile_error "overflowing constant 2nd operand rejected (CARDINAL16)" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWOR; VAR x: CARDINAL16; BEGIN x := BWOR(x, 65536) END NegTestBitOp."

check_compile_error "overflowing constant 2nd operand rejected (CONST)" \
  "MODULE NegTestBitOp; FROM SYSTEM IMPORT BWAND; CONST C = BWAND(VAL(CARDINAL16, 1), 70000); BEGIN END NegTestBitOp."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF
