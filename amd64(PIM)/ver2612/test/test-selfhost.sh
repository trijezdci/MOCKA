#!/bin/sh
# fixed-point self-hosting verification test for MOCKA 2612
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"

case "$(uname -s)" in
  Darwin)
    TARGET_FLAG="-mach"
    DEF_OPTS="DefaultOpts.darwin.def"
    DBG_FMT="CgDbgFmt.dwarf.def"
    DBG_MOD="CgDebug.dwarf.mod"
    ;;
  FreeBSD)
    TARGET_FLAG="-elf"
    DEF_OPTS="DefaultOpts.bsd.def"
    DBG_FMT="CgDbgFmt.dwarf.def"
    DBG_MOD="CgDebug.dwarf.mod"
    ;;
  *)
    TARGET_FLAG="-elf"
    DEF_OPTS="DefaultOpts.linux.def"
    DBG_FMT="CgDbgFmt.stabs.def"
    DBG_MOD="CgDebug.stabs.mod"
    ;;
esac

MODS="VersionInfo DefaultOpts CgDbgFmt CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"

"$REPO_ROOT/src/bootstrap-mocka64.sh"

STAGE3="$REPO_ROOT/bin/mocka2612-stage3"
STAGE4="$REPO_ROOT/bin/mocka2612-stage4"
WORKDIR="$REPO_ROOT/stage4"
OPTS="$TARGET_FLAG -nowarn -asm $REPO_ROOT/devtools/asm -link $REPO_ROOT/devtools/link -syslib $REPO_ROOT/lib -d $REPO_ROOT/m2rts -d $REPO_ROOT/lib -d $REPO_ROOT/lib64 -d $WORKDIR"

echo "*** [stage4] compiler: $("$STAGE3" -version) ***"
mkdir -p "$WORKDIR"
cd "$WORKDIR"
rm -f *.def *.mod *.sym *.dep *.o *.s *_errors Mocka
cp -p "$REPO_ROOT/src/"*.def "$REPO_ROOT/src/"*.mod .
cp -p "$DEF_OPTS" DefaultOpts.def
  cp -p "$DBG_FMT" CgDbgFmt.def
  cp -p "$DBG_MOD" CgDebug.mod

for mod in $MODS; do
  echo "*** [stage4] compiling $mod.def ***"
  "$STAGE3" $OPTS -s "$mod"
done
for mod in $MODS; do
  echo "*** [stage4] compiling $mod.mod ***"
  "$STAGE3" $OPTS -S -c "$mod"
done
echo "*** [stage4] building Mocka ***"
"$STAGE3" $OPTS -S -c Mocka
"$STAGE3" $OPTS -S -p Mocka
cp -p "$WORKDIR/Mocka" "$STAGE4"

strip --strip-debug "$STAGE3" "$STAGE4" 2>/dev/null || true; if cmp -s "$STAGE3" "$STAGE4"; then
  echo "PASS: stage3 and stage4 are byte-identical"
  rm -rf "$REPO_ROOT/stage1" "$REPO_ROOT/stage2" "$REPO_ROOT/stage3" "$REPO_ROOT/stage4" \
         "$REPO_ROOT/bin/mocka2612-stage1" "$REPO_ROOT/bin/mocka2612-stage2" \
         "$REPO_ROOT/bin/mocka2612-stage3" "$REPO_ROOT/bin/mocka2612-stage4"
  exit 0
else
  echo "FAIL: stage3 and stage4 differ"
  exit 1
fi

# EOF
