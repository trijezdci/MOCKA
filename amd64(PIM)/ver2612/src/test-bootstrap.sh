#!/bin/sh
set -e
ROOT=/mnt/mocka32/ver2612
MODS="VersionInfo DefaultOpts CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"

build_stage() {
  COMPILER="$1"
  WORKDIR="$2"
  OUTBIN="$3"
  OPTS="-elf -nowarn -asm $ROOT/devtools/asm -link $ROOT/devtools/link -syslib $ROOT/lib -d $ROOT/m2rts -d $ROOT/lib -d $ROOT/lib64 -d $ROOT/src -d $WORKDIR"

  echo "=== Building $OUTBIN using $COMPILER in $WORKDIR ==="
  mkdir -p "$WORKDIR"
  cd "$WORKDIR"
  rm -f *.def *.mod *.sym *.dep *.o *.s *_errors Mocka
  cp -p "$ROOT/src/"*.def "$ROOT/src/"*.mod .

  for mod in $MODS; do
    "$COMPILER" $OPTS -s "$mod"
  done
  for mod in $MODS; do
    "$COMPILER" $OPTS -S -c "$mod"
  done
  "$COMPILER" $OPTS -S -c Mocka
  "$COMPILER" $OPTS -S -p Mocka
  cp -p "$WORKDIR/Mocka" "$OUTBIN"
  "$OUTBIN" -version
}

build_stage "$ROOT/bin/mocka2612-amd64-stage1" "$ROOT/stage2" "$ROOT/bin/mocka2612-amd64-stage2"
build_stage "$ROOT/bin/mocka2612-amd64-stage2" "$ROOT/stage3" "$ROOT/bin/mocka2612-amd64-stage3"
build_stage "$ROOT/bin/mocka2612-amd64-stage3" "$ROOT/stage3" "$ROOT/bin/mocka2612-amd64-stage4"

if cmp -s "$ROOT/bin/mocka2612-amd64-stage3" "$ROOT/bin/mocka2612-amd64-stage4"; then
  cp -p "$ROOT/bin/mocka2612-amd64-stage4" "$ROOT/bin/mocka2612-amd64"
  echo "SUCCESS: stage3 and stage4 are byte-identical! Installed $ROOT/bin/mocka2612-amd64"
else
  echo "DIFF: stage3 and stage4 differ"
  exit 1
fi
