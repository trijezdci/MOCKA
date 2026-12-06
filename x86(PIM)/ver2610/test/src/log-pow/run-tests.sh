#!/bin/sh

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
MOCKA="$REPO_ROOT/devtools/mocka32"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestLogPow

"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -S -c TestLogPow
"$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -p TestLogPow

./TestLogPow

echo ""
echo "*** Testing Compile-Time Checks ***"

# Negative compile-time checks (must all fail to compile)
neg_passed=0
neg_failed=0
neg_total=0

check_compile_error() {
  desc="$1"
  src="$2"
  echo "--- $desc ---"
  rm -f NegTestLogPow.*
  printf '%s\n' "$src" > NegTestLogPow.mod
  "$MOCKA" -d "$LIB_DIR" -d "$LIB64_DIR" -c NegTestLogPow >/dev/null 2>&1 || true
  if [ -f NegTestLogPow.o ]; then
    echo " failed (unexpectedly compiled)"
    neg_failed=$((neg_failed + 1))
  else
    echo " passed"
    neg_passed=$((neg_passed + 1))
  fi
  rm -f NegTestLogPow.*
}

check_compile_error "CONST LOG2(0)" "MODULE NegTestLogPow; CONST C = LOG2(0); BEGIN END NegTestLogPow."
check_compile_error "CONST LOG10(0)" "MODULE NegTestLogPow; CONST C = LOG10(0); BEGIN END NegTestLogPow."
check_compile_error "expr LOG2(0)" "MODULE NegTestLogPow; VAR x: CARDINAL; BEGIN x := LOG2(0) END NegTestLogPow."
check_compile_error "expr LOG10(0)" "MODULE NegTestLogPow; VAR x: CARDINAL; BEGIN x := LOG10(0) END NegTestLogPow."
check_compile_error "POW2 CARDINAL16 overflow" "MODULE NegTestLogPow; CONST C = POW2(VAL(CARDINAL16, 16)); BEGIN END NegTestLogPow."
check_compile_error "POW10 CARDINAL32 overflow" "MODULE NegTestLogPow; CONST C = POW10(VAL(CARDINAL32, 10)); BEGIN END NegTestLogPow."
check_compile_error "POW2 CARDINAL64 overflow" "MODULE NegTestLogPow; CONST C = POW2(64); BEGIN END NegTestLogPow."
check_compile_error "POW10 CARDINAL64 overflow" "MODULE NegTestLogPow; CONST C = POW10(20); BEGIN END NegTestLogPow."
check_compile_error "signed INTEGER rejected" "MODULE NegTestLogPow; VAR i: INTEGER32; BEGIN i := 8; i := LOG2(i) END NegTestLogPow."

neg_total=$((neg_passed + neg_failed))

echo ""
echo "Summary: $neg_passed passed, $neg_failed failed, $neg_total total."
[ "$neg_failed" -eq 0 ]

# EOF
