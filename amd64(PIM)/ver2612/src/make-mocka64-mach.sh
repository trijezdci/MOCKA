#!/bin/sh
# cross-compile MOCKA 2612 to macOS x86-64 Mach-O assembly
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
SRC_DIR="$REPO_ROOT/src"
LIB_DIR="$REPO_ROOT/lib"
RTS_DIR="$REPO_ROOT/m2rts"
LIB64_DIR="$REPO_ROOT/lib64"
OUT_DIR="$REPO_ROOT/mach64"
MOCKA="$DEVTOOLS_DIR/mocka64"

echo "*** cross-compiling for macOS x86-64 with $("$MOCKA" -version) ***"
rm -rf "$OUT_DIR"
mkdir -p "$OUT_DIR/m2rts" "$OUT_DIR/lib" "$OUT_DIR/lib64" "$OUT_DIR/src"

# generate Mach-O runtime assembly files
sed -e 's/\bmain\b/_main/g' \
  -e 's/\bM2ROOT\b/_M2ROOT/g' \
  -e 's/\bwrite\b/_write/g' \
  -e 's/\bexit\b/_exit/g' \
  -e 's/__errno_location/___error/g' \
  -e 's/\bGetArgs\b/_GetArgs/g' \
  -e 's/\bGetEnv\b/_GetEnv/g' \
  -e 's/\bErrNo\b/_ErrNo/g' \
  -e 's/\bexit_\b/_exit_/g' \
  -e 's/\bReturnErr_\b/_ReturnErr_/g' \
  -e 's/\bBoundErr_\b/_BoundErr_/g' \
  -e 's/\bCaseErr_\b/_CaseErr_/g' \
  -e 's/\bTransfer_\b/_Transfer_/g' \
  -e 's/\bNewProcess_\b/_NewProcess_/g' \
  -e 's/\bRealOne_\b/_RealOne_/g' \
  -e 's/\bRealLog2e_\b/_RealLog2e_/g' \
  -e 's/\bRealLn2_\b/_RealLn2_/g' \
  -e 's/\bTwoExp31_\b/_TwoExp31_/g' \
  -e 's/\bTwoExp32_\b/_TwoExp32_/g' \
  -e 's/\bTwoExp64_\b/_TwoExp64_/g' \
  -e 's/\bTwoExp63_\b/_TwoExp63_/g' \
  -e 's/\bfpucw_round_to_nearest\b/_fpucw_round_to_nearest/g' \
  -e 's/\bfpucw_round_to_zero\b/_fpucw_round_to_zero/g' \
  -e 's/\bfpucw_round_to_inf\b/_fpucw_round_to_inf/g' \
  -e 's/\bfpucw_round_to_neginf\b/_fpucw_round_to_neginf/g' \
  -e 's/\bLog2_16_\b/_Log2_16_/g' -e 's/\bLog2_32_\b/_Log2_32_/g' -e 's/\bLog2_64_\b/_Log2_64_/g' \
  -e 's/\bPow2_16_\b/_Pow2_16_/g' -e 's/\bPow2_32_\b/_Pow2_32_/g' -e 's/\bPow2_64_\b/_Pow2_64_/g' \
  -e 's/\bLog10_16_\b/_Log10_16_/g' -e 's/\bLog10_32_\b/_Log10_32_/g' -e 's/\bLog10_64_\b/_Log10_64_/g' \
  -e 's/\bPow10_16_\b/_Pow10_16_/g' -e 's/\bPow10_32_\b/_Pow10_32_/g' -e 's/\bPow10_64_\b/_Pow10_64_/g' \
  -e 's/\bDISPLAY_\b/_DISPLAY_/g' \
  -e 's/\b__errno_location\b/___error/g' \
  -e 's/\b_M2ROOT\b/_M2ROOT/g' \
  -e 's/\.single\t0r/.float\t/g' \
  -e 's/\.double\t0r/.double\t/g' \
  "$RTS_DIR/M2RTS.s" > "$OUT_DIR/m2rts/M2RTS.s"

sed -e 's/\bBwAnd/_BwAnd/g' -e 's/\bBwOr/_BwOr/g' -e 's/\bBwNot/_BwNot/g' \
  "$RTS_DIR/BitOp.s" > "$OUT_DIR/m2rts/BitOp.s"

sed -e 's/\bShl/_Shl/g' -e 's/\bShr/_Shr/g' -e 's/\bAShr/_AShr/g' \
  "$RTS_DIR/BitShift.s" > "$OUT_DIR/m2rts/BitShift.s"

sed -e 's/\b_SetJmp\b/_SetJmp/g' -e 's/\b_LongJmp\b/_LongJmp/g' -e 's/\bDISPLAY_\b/_DISPLAY_/g' \
  "$RTS_DIR/Exceptions.s" > "$OUT_DIR/m2rts/Exceptions.s"

sed -e 's/\bLTRUNC\b/_LTRUNC/g' -e 's/\bLFLOAT\b/_LFLOAT/g' -e 's/\bATOF\b/_ATOF/g' -e 's/\bstrtod\b/_strtod/g' \
  "$RTS_DIR/LREAL.s" > "$OUT_DIR/m2rts/LREAL.s"

cp "$RTS_DIR"/*.def "$OUT_DIR/m2rts/"
cd "$OUT_DIR/m2rts"
for mod in BitShift BitOp Exceptions LREAL; do
  echo "*** compiling [m2rts] $mod.def ***"
  "$MOCKA" -mach -nog -d "$OUT_DIR/m2rts" -s "$mod"
done

# compile standard library
LIB_ALL="Arguments Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 libc SysLib Storage MemPools BasicIO miscc Signals TextIO ByteIO"
LIB_MOD="Arguments Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 SysLib Storage MemPools BasicIO miscc Signals TextIO ByteIO"
cp "$LIB_DIR"/*.def "$LIB_DIR"/*.mod "$LIB_DIR/libc.c" "$OUT_DIR/lib/"
cp "$LIB_DIR/SysLib.darwin.def" "$OUT_DIR/lib/SysLib.def"
cd "$OUT_DIR/lib"
for mod in $LIB_ALL; do
  echo "*** compiling [lib] $mod.def ***"
  "$MOCKA" -mach -nog -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -s "$mod"
done
for mod in $LIB_MOD; do
  echo "*** compiling [lib] $mod.mod ***"
  "$MOCKA" -mach -nog -asm /bin/true -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -S -c "$mod"
done

# compile 64-bit numeric library
LIB64_MODS="NumStatus CardinalMath LongCardMath NumStatusIO CardinalIO LongCardIO CARD64 Card64IO INT64 Int64IO"
cp "$LIB64_DIR"/*.def "$LIB64_DIR"/*.mod "$OUT_DIR/lib64/"
cd "$OUT_DIR/lib64"
for mod in $LIB64_MODS; do
  echo "*** compiling [lib64] $mod.def ***"
  "$MOCKA" -mach -nog -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -s "$mod"
done
for mod in $LIB64_MODS; do
  echo "*** compiling [lib64] $mod.mod ***"
  "$MOCKA" -mach -nog -asm /bin/true -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -S -c "$mod"
done

# compile compiler modules
MODULES="VersionInfo DefaultOpts CgDbgFmt CgAssOut CgUtilities DfFiles MockaArgs MockaBind MockaComp MockaMake MockaShell PaDecls SuErrors SuValues SuAlloc3 SuAlloc2 SuAlloc GcgStorage CgBase SuBase CgTypeMap SuTokens CgMobil FileName SuTree PaSymSets IR DfTable RegAlloc Prints GcgTab Emit TrStmts TrBase PaBodies DfScopes CgDebug TrStProc TrSets TrParam TrExpr TrDesig TrCompat"
cp "$SRC_DIR"/*.def "$SRC_DIR"/*.mod "$OUT_DIR/src/"
cd "$OUT_DIR/src"
cp DefaultOpts.darwin.def DefaultOpts.def
cp CgDbgFmt.dwarf.def CgDbgFmt.def
cp CgDebug.dwarf.mod CgDebug.mod
for mod in $MODULES; do
  echo "*** compiling [src] $mod.def ***"
  "$MOCKA" -mach -nog -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -d "$OUT_DIR/src" -s "$mod"
done
for mod in $MODULES; do
  echo "*** compiling [src] $mod.mod ***"
  "$MOCKA" -mach -nog -asm /bin/true -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -d "$OUT_DIR/src" -S -c "$mod"
done
echo "*** compiling [src] Mocka.mod ***"
"$MOCKA" -mach -nog -asm /bin/true -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -d "$OUT_DIR/src" -S -c Mocka
"$MOCKA" -mach -nog -asm /bin/true -link /bin/true -d "$OUT_DIR/m2rts" -d "$OUT_DIR/lib" -d "$OUT_DIR/lib64" -d "$OUT_DIR/src" -S -p Mocka

# generate macOS native build script
cat << 'MACSCRIPT' > "$OUT_DIR/build-macos.sh"
#!/bin/sh
# assemble and link native macOS x86-64 Mocka
set -e
DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$DIR"
echo "*** assembling m2rts ***"
for f in m2rts/*.s; do
  clang -arch x86_64 -c "$f" -o "${f%.s}.o"
done
echo "*** assembling lib ***"
for f in lib/*.s; do
  clang -arch x86_64 -c "$f" -o "${f%.s}.o"
done
clang -arch x86_64 -c lib/libc.c -o lib/libc.o
echo "*** assembling lib64 ***"
for f in lib64/*.s; do
  clang -arch x86_64 -c "$f" -o "${f%.s}.o"
done
echo "*** assembling src ***"
for f in src/*.s; do
  clang -arch x86_64 -c "$f" -o "${f%.s}.o"
done
echo "*** linking native macOS x86-64 Mocka ***"
clang -arch x86_64 -o "$DIR/Mocka" src/*.o lib64/*.o lib/*.o m2rts/*.o -lm
file "$DIR/Mocka"
MACSCRIPT
chmod +x "$OUT_DIR/build-macos.sh"
echo "Mach-O assembly tree placed in $OUT_DIR"
echo "done."

# EOF
