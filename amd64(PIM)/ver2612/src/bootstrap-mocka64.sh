#!/bin/sh
# multi-stage bootstrap script for MOCKA 2612 (AMD64 native)
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"

case "$(uname -s)" in
  Darwin)
    TARGET_FLAG="-mach"
    DEF_OPTS="DefaultOpts.darwin.def"
    DBG_FMT="CgDbgFmt.dwarf.def"
    DBG_MOD="CgDebug.dwarf.mod"
    FINAL_BIN="$REPO_ROOT/bin/mocka2612-mach-amd64"
    ;;
  FreeBSD)
    TARGET_FLAG="-elf"
    DEF_OPTS="DefaultOpts.bsd.def"
    DBG_FMT="CgDbgFmt.dwarf.def"
    DBG_MOD="CgDebug.dwarf.mod"
    FINAL_BIN="$REPO_ROOT/bin/mocka2612-bsd-amd64"
    ;;
  *)
    TARGET_FLAG="-elf"
    DEF_OPTS="DefaultOpts.linux.def"
    DBG_FMT="CgDbgFmt.stabs.def"
    DBG_MOD="CgDebug.stabs.mod"
    FINAL_BIN="$REPO_ROOT/bin/mocka2612-linux-amd64"
    ;;
esac

MODS="VersionInfo DefaultOpts CgDbgFmt CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"

build_stage() {
  STAGE="$1"
  COMPILER="$2"
  WORKDIR="$3"
  OUTBIN="$4"
  OPTS="$TARGET_FLAG -nowarn -asm $REPO_ROOT/devtools/asm -link $REPO_ROOT/devtools/link -syslib $REPO_ROOT/lib -d $REPO_ROOT/m2rts -d $REPO_ROOT/lib -d $REPO_ROOT/lib64 -d $WORKDIR"

  echo "*** [$STAGE] compiler: $("$COMPILER" -version) ***"
  mkdir -p "$WORKDIR"
  cd "$WORKDIR"
  rm -f *.def *.mod *.sym *.dep *.o *.s *_errors Mocka
  cp -p "$REPO_ROOT/src/"*.def "$REPO_ROOT/src/"*.mod .
  cp -p "$DEF_OPTS" DefaultOpts.def
  cp -p "$DBG_FMT" CgDbgFmt.def
  cp -p "$DBG_MOD" CgDebug.mod

  for mod in $MODS; do
    echo "*** [$STAGE] compiling $mod.def ***"
    "$COMPILER" $OPTS -s "$mod"
  done
  for mod in $MODS; do
    echo "*** [$STAGE] compiling $mod.mod ***"
    "$COMPILER" $OPTS -S -c "$mod"
  done
  echo "*** [$STAGE] building Mocka ***"
  "$COMPILER" $OPTS -S -c Mocka
  "$COMPILER" $OPTS -S -p Mocka
  cp -p "$WORKDIR/Mocka" "$OUTBIN"
}

build_stage "stage1" "$FINAL_BIN" "$REPO_ROOT/stage1" "$REPO_ROOT/bin/mocka2612-stage1"
build_stage "stage2" "$REPO_ROOT/bin/mocka2612-stage1" "$REPO_ROOT/stage2" "$REPO_ROOT/bin/mocka2612-stage2"
build_stage "stage3" "$REPO_ROOT/bin/mocka2612-stage2" "$REPO_ROOT/stage3" "$REPO_ROOT/bin/mocka2612-stage3"

cp -p "$REPO_ROOT/bin/mocka2612-stage3" "$FINAL_BIN"
echo "*** Installed $FINAL_BIN ***"

# EOF
