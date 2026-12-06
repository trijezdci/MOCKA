#!/bin/sh

# build script for MOCKA 2610 standard library

set -e

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
LIB_DIR="$REPO_ROOT/lib"

# all modules in .def dependency order
ALL_MODULES="Arguments BitShift Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 libc SysLib Storage MemPools LREAL Exceptions BasicIO miscc Signals TextIO ByteIO"

# Modula-2 modules with .mod implementations
M2_MODULES="Arguments Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 SysLib Storage MemPools BasicIO Signals TextIO ByteIO"

cd "$LIB_DIR"

# clean
rm -f *.sym *.dep *.o testmockalib bench1 bench2

# assemble assembly modules (i386)
echo "*** assembling runtime support ***"
/usr/bin/as --32 -o M2RTS.o M2RTS.s
/usr/bin/as --32 -o BitShift.o BitShift.s
/usr/bin/as --32 -o Exceptions.o Exceptions.s

# compile C support modules (32-bit)
for mod in LREAL libc miscc; do
  echo "*** compiling $mod.c ***"
  gcc -c -m32 -o "$mod.o" "$mod.c"
done

echo "*** compiling with $("$DEVTOOLS_DIR/mocka32" -version) ***"

# compile interfaces
for mod in $ALL_MODULES; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -s "$mod"
done

# compile implementations
for mod in $M2_MODULES; do
  echo "*** compiling $mod.mod ***"
  "$DEVTOOLS_DIR/mocka32" -d "$LIB_DIR" -S -c "$mod"
done

# EOF
