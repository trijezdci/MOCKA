#!/bin/sh

# cross-build script for MOCKA 2612 (32-bit host -> AMD64 target)

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
HOST_ROOT="/mnt/mocka32/ver2610"
DEVTOOLS_DIR="$HOST_ROOT/devtools"
LIB_DIR="$HOST_ROOT/lib"
LIB64_DIR="$HOST_ROOT/lib64"
SRC_DIR="$REPO_ROOT/src"

MODULES="VersionInfo CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"

cd "$SRC_DIR"

echo "*** compiling with $("$DEVTOOLS_DIR/mocka32" -version) ***"

# clean
rm -f *.sym *.dep *.o *.s Mocka

# compile interfaces
for mod in $MODULES; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -s "$mod"
done

# compile implementations
for mod in $MODULES; do
  echo "*** compiling $mod.mod ***"
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -c "$mod"
done

# compile and link main program
echo "*** building Mocka ***"
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -c Mocka
"$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -p Mocka

# EOF
