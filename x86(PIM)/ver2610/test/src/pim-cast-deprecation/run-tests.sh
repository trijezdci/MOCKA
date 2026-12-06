#!/bin/sh

# tests for PIM type transfer syntax deprecation warning

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
COMPILER="$REPO_ROOT/bin/mocka2610"
ASM="$REPO_ROOT/devtools/asm"
LINK="$REPO_ROOT/devtools/link"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"

cd "$SCRIPT_DIR"

rm -f *.sym *.dep *.o *.s TestPimCastDeprecation compile.log

"$COMPILER" -elf -asm "$ASM" -link "$LINK" -syslib "$LIB_DIR" \
  -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c TestPimCastDeprecation > compile.log 2>&1

"$COMPILER" -elf -asm "$ASM" -link "$LINK" -syslib "$LIB_DIR" \
  -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -p TestPimCastDeprecation >> compile.log 2>&1

./TestPimCastDeprecation

echo ""
echo "*** Testing Deprecation Warning Checks ***"

warn_passed=0
warn_failed=0

echo "--- emits warning for PIM type transfer syntax (3 occurrences) ---"
count=$(grep -c "PIM type transfer syntax is deprecated, use SYSTEM.CAST instead." compile.log || true)
if [ "$count" -eq 3 ]; then
  echo " passed"
  warn_passed=$((warn_passed + 1))
else
  echo " failed (expected 3 warnings, got $count)"
  cat compile.log
  warn_failed=$((warn_failed + 1))
fi

echo "--- no warning emitted when only SYSTEM.CAST and VAL are used ---"
rm -f NoWarnCast.* no_warn.log
cat > NoWarnCast.mod << 'EOF'
MODULE NoWarnCast;
FROM SYSTEM IMPORT BYTE, CAST;
VAR c: CHAR; b: BYTE; x: CARDINAL32;
BEGIN
  c := 'A';
  b := CAST(BYTE, c);
  x := VAL(CARDINAL32, 42);
END NoWarnCast.
EOF
"$COMPILER" -elf -asm "$ASM" -link "$LINK" -syslib "$LIB_DIR" \
  -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SCRIPT_DIR" -S -c NoWarnCast > no_warn.log 2>&1
if grep -q "deprecated" no_warn.log; then
  echo " failed (unexpected deprecation warning)"
  cat no_warn.log
  warn_failed=$((warn_failed + 1))
else
  echo " passed"
  warn_passed=$((warn_passed + 1))
fi
rm -f NoWarnCast.* no_warn.log compile.log

warn_total=$((warn_passed + warn_failed))

echo ""
echo "Summary: $warn_passed passed, $warn_failed failed, $warn_total total."
[ "$warn_failed" -eq 0 ]

# EOF
