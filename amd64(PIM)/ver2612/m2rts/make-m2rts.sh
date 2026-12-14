#!/bin/sh
# build script for MOCKA 2612 low-level runtime support (AMD64)
set -e
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"
DEVTOOLS_DIR="$REPO_ROOT/devtools"
RTS_DIR="$SCRIPT_DIR"

RTS_ASM="M2RTS BitShift BitOp Exceptions LREAL"
RTS_DEFS="BitShift BitOp Exceptions LREAL"

cd "$RTS_DIR"
rm -f *.sym *.dep *.o

echo "*** assembling m2rts runtime support ***"
case "$(uname -s)" in
  FreeBSD)
    sed 's/__errno_location/__error/g' M2RTS.s > M2RTS.bsd.s
    ${CC:-cc} -c -o M2RTS.o M2RTS.bsd.s
    rm -f M2RTS.bsd.s
    for mod in BitShift BitOp Exceptions LREAL; do
      ${CC:-cc} -c -o "$mod.o" "$mod.s"
    done
    ;;
  Darwin)
    for mod in $RTS_ASM; do
      clang -arch x86_64 -c -o "$mod.o" "$mod.s"
    done
    ;;
  *)
    for mod in $RTS_ASM; do
      /usr/bin/as --64 --noexecstack -o "$mod.o" "$mod.s"
    done
    ;;
esac

echo "*** compiling m2rts interfaces with $("$DEVTOOLS_DIR/mocka64" -version) ***"
for mod in $RTS_DEFS; do
  echo "*** compiling $mod.def ***"
  "$DEVTOOLS_DIR/mocka64" -d "$RTS_DIR" -s "$mod"
done

# EOF
