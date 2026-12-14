#!/bin/sh
# build script for MOCKA 2612 (AMD64 native)
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
RTS_DIR="$REPO_ROOT/m2rts"
LIB_DIR="$REPO_ROOT/lib"
LIB64_DIR="$REPO_ROOT/lib64"
SRC_DIR="$REPO_ROOT/src"

MODULES="VersionInfo DefaultOpts CgDbgFmt CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"

cd "$SRC_DIR"
case "$(uname -s)" in
  Darwin)
    cp -p DefaultOpts.darwin.def DefaultOpts.def
    cp -p CgDbgFmt.dwarf.def CgDbgFmt.def
    cp -p CgDebug.dwarf.mod CgDebug.mod
    ;;
  FreeBSD)
    cp -p DefaultOpts.bsd.def DefaultOpts.def
    cp -p CgDbgFmt.dwarf.def CgDbgFmt.def
    cp -p CgDebug.dwarf.mod CgDebug.mod
    ;;
  *)
    cp -p DefaultOpts.linux.def DefaultOpts.def
    cp -p CgDbgFmt.stabs.def CgDbgFmt.def
    cp -p CgDebug.stabs.mod CgDebug.mod
    ;;
esac

echo "*** compiling with $("$DEVTOOLS_DIR/mocka64" -version) ***"
rm -f *.sym *.dep *.o *.s Mocka

for mod in $MODULES; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -s "$mod"
done

for mod in $MODULES; do
  echo "*** compiling $mod.mod ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -c "$mod"
done

echo "*** building Mocka ***"
"$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -c Mocka
"$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -d "$LIB64_DIR" -d "$SRC_DIR" -S -p Mocka

# EOF
