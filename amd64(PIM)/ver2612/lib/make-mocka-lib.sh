#!/bin/sh
# build script for MOCKA 2612 standard library (AMD64)
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
RTS_DIR="$REPO_ROOT/m2rts"
LIB_DIR="$REPO_ROOT/lib"

# all modules in .def dependency order (excluding m2rts modules)
ALL_MODULES="Arguments Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 libc SysLib Storage MemPools BasicIO miscc Signals TextIO ByteIO"

# Modula-2 modules with .mod implementations
M2_MODULES="Arguments Clock ErrNumbers InOut MathLib NumConv RealConv Strings Strings1 SysLib Storage MemPools BasicIO miscc Signals TextIO ByteIO"

cd "$LIB_DIR"
rm -f *.sym *.dep *.o *.s testmockalib bench1 bench2

case "$(uname -s)" in
  Darwin)
    cp -p SysLib.darwin.def SysLib.def
    C_COMP="clang -arch x86_64 -O2"
    ;;
  FreeBSD)
    cp -p SysLib.bsd.def SysLib.def
    C_COMP="${CC:-cc} -O2"
    ;;
  *)
    cp -p SysLib.linux.def SysLib.def
    C_COMP="gcc -m64 -O2"
    ;;
esac

echo "*** compiling libc.c ***"
$C_COMP -c libc.c -o libc.o

echo "*** compiling with $("$DEVTOOLS_DIR/mocka64" -version) ***"
for mod in $ALL_MODULES; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -s "$mod"
done

for mod in $M2_MODULES; do
  echo "*** compiling $mod.mod ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -d "$LIB_DIR" -S -c "$mod"
done

# EOF
