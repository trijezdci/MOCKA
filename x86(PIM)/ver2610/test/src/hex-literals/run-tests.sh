#!/bin/sh

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
MOCKA="$REPO_ROOT/devtools/mocka32"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestHexLiterals

"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -S -c TestHexLiterals
"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -p TestHexLiterals

./TestHexLiterals

echo ""
echo "*** Testing Compile-Time Checks ***"

neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestHex.*
  printf '%s\n' "$src" > NegTestHex.mod
  "$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -c NegTestHex >/dev/null 2>&1 || true
  if [ -f NegTestHex.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestHex.*
}

check_compile_error "bare 0x rejected" "MODULE NegTestHex; CONST C = 0x; BEGIN END NegTestHex."
check_compile_error "uppercase 0X prefix rejected" "MODULE NegTestHex; CONST C = 0X10; BEGIN END NegTestHex."
check_compile_error "lowercase hex digits rejected" "MODULE NegTestHex; CONST C = 0xff; BEGIN END NegTestHex."
check_compile_error "invalid hex digit G rejected" "MODULE NegTestHex; CONST C = 0x1G; BEGIN END NegTestHex."
check_compile_error "0x with H suffix rejected" "MODULE NegTestHex; CONST C = 0x10H; BEGIN END NegTestHex."
check_compile_error "64-bit overflow rejected" "MODULE NegTestHex; CONST C = 0x10000000000000000; BEGIN END NegTestHex."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF
